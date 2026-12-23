import LinearMatroid.Lifting
import LinearMatroid.Plan
import LinearMatroid.Queries

/-! Worst-case comparison complexity of exact labelled heap evaluation. -/
namespace LinearMatroid.Offline
open Residual

def injective (v : Weight) := ∀ x y, v x = v y → x = y
def Answer (s : Word) (K : Worlds) :=
  ∃ a : Test, ∀ v, K v → ∀ x ∈ keys s, a x = true ↔ wins v s x

def size (s : Word) := (keys s).length
def rank (s : Word) := run (fun _ => true) s 0

private theorem sameRank (v : Weight) (s r : Word) (p : (keys r).Perm (keys s))
    (eq : ∀ t q, run (cheap v t) r q = run (cheap v t) s q) : rank r = rank s := by
  have bound (xs : IDs) : ∃ t, ∀ x ∈ xs, v x < t := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨t+v x+1, by intro y hy; rcases List.mem_cons.mp hy with rfl|hy
                         · omega
                         · have := h y hy; omega⟩
  obtain ⟨t,ht⟩ := bound (keys s)
  have hs : ∀ x ∈ keys s, cheap v t x = true := fun x hx => decide_eq_true (ht x hx)
  unfold rank
  exact (run_agree (s:=r) (f:=cheap v t) (g:=fun _ => true)
    (fun x hx => hs x (p.subset hx)) 0).symm.trans
      ((eq t 0).trans (run_agree (g:=fun _ => true) hs 0))

private theorem sameWin {v : Weight} {s r : Word}
    (eq : ∀ t q, run (cheap v t) r q = run (cheap v t) s q) (x : Nat) :
    wins v r x ↔ wins v s x := by
  change run (cheap v (v x)) r 0 < run (cheap v (v x+1)) r 0 ↔ _
  rw [eq,eq]
  rfl

private theorem emptyLeaf {K : Worlds} {s : Word} {n : Nat} (h : ¬∃ v, K v) :
    Can K (Answer s) n :=
  .leaf ⟨fun _ => false,fun v hv => (h ⟨v,hv⟩).elim⟩

private theorem base (P : Worlds) (s : Word) (h : size s ≤ 1024) :
    Can P (Answer s) (4096*size s) := by
  classical
  refine ((allPairs P s).bind (m := 0) (target := Answer s) ?_).mono ?_
  · intro K _ same
    by_cases ex : ∃ w, K w
    · obtain ⟨w,hw⟩ := ex
      refine .leaf ⟨fun x => decide (wins w s x), fun v hv x hx => ?_⟩
      exact decide_eq_true_iff.trans (wins_agree (same w v hw hv) hx)
    · exact emptyLeaf ex
  · change size s ^ 2 + 0 ≤ _
    rw [Nat.pow_two,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem sampleSize {l : Bool} {v : Weight} {ps : List Batch}
    (g : ∀ b ∈ ps, Good l v b.g) :
    4*size (small l ps) ≤ size (full ps) + 3*ps.length := by
  induction ps with
  | nil => simp [size,small,full]
  | cons b ps ih =>
    rw [List.forall_mem_cons] at g
    specialize ih g.2
    have := g.1.hi
    simp only [size,small,full,List.flatMap_cons,keys_append,keys_batch,
      List.length_append,List.length_cons] at ih ⊢
    omega

def marked (a : Test) (ps : List Batch) : Test := fun x => decide (x ∈ picked a ps)

theorem certified {s : Word} {l : Bool} {ps : List Batch} {a : Test} {v : Weight}
    (inj : injective v) (nd : (keys s).Nodup) (perm : (keys (full ps)).Perm (keys s))
    (good : ∀ b ∈ ps, Good l v b.g)
    (eq : ∀ t q, run (cheap v t) (full ps) q = run (cheap v t) s q)
    (ans : ∀ x ∈ keys (small l ps), a x = true ↔ wins v (small l ps) x)
    (x : Nat) (hm : marked a ps x = true) : wins v s x ↔ l = false := by
  obtain ⟨_, y, hy, ay, _, ht⟩ := (lift inj a ps good (perm.nodup_iff.mpr nd)).2 x
    (of_decide_eq_true hm)
  rw [← sameWin eq]
  specialize ans y hy
  cases l <;> simp [transfer] at ht ay ans ⊢
  · exact ht (ans.mp ay)
  · intro hx
    have := ans.mpr (ht hx)
    simp_all

private theorem gain {s : Word} {l : Bool} {v : Weight} {ps : List Batch} {a : Test}
    (perm : (keys (full ps)).Perm (keys s))
    (good : ∀ b ∈ ps, Good l v b.g)
    (few : 96*ps.length ≤ size (full ps))
    (orient : if l then 2*rank (full ps) ≤ size (full ps)
              else size (full ps) ≤ 2*rank (full ps))
    (ar : (keys (small l ps)).countP a = rank (small l ps)) :
    16*(size (small l ps) + size (reduce l (marked a ps) s)) ≤ 15*size s := by
  have hp := progress good few orient ar
  have inc : (picked a ps).length ≤ (keys s).countP (marked a ps) := by
    rw [← List.Perm.countP_eq _ perm]
    have eq : (picked a ps).countP (marked a ps) = (picked a ps).length :=
      List.countP_eq_length.mpr (fun x hx => by simp [marked,hx])
    rw [← eq]
    exact (sublists good a).2.countP_le
  have := key_count l (marked a ps) s 0
  have := perm.length_eq
  unfold size
  omega

/-- A single decision tree for all weight assignments in P. The only
branching operation charged is a comparison of two occurrence weights. -/
theorem solve (s : Word) (P : Worlds) (nd : (keys s).Nodup)
    (inj : ∀ w, P w → injective w) : Can P (Answer s) (4096 * size s) := by
  classical
  induction s using WellFounded.induction (measure size).wf generalizing P with
  | h s ih =>
    by_cases short : size s ≤ 1024
    · exact base P s short
    obtain ⟨bs,flat,cost,known⟩ := blocks P s
    refine (known.bind (m := 3840 * size s) (target := Answer s) ?_).mono
      (by unfold size; omega)
    intro K sub same
    by_cases ex : ∃ w, K w
    · obtain ⟨w,hw⟩ := ex
      let l := decide (2*rank s ≤ size s)
      obtain ⟨ps,len,perm,correct⟩ := plan l w bs
      rw [flat] at perm correct
      have ok := fun v hv => correct v (same w v hw hv)
      obtain ⟨good,eq⟩ := ok w hw
      have size_eq : size (full ps) = size s := perm.length_eq
      have few : 96*ps.length ≤ size (full ps) := by
        change 256*bs.length ≤ size s + 256 at cost
        omega
      have orient : if l then 2*rank (full ps) ≤ size (full ps)
                    else size (full ps) ≤ 2*rank (full ps) := by
        rw [size_eq,sameRank w s _ perm eq]
        simp only [l,decide_eq_true_eq]
        split <;> omega
      have tiny : size (small l ps) < size s := by
        have := sampleSize good
        omega
      have nds := (sublists good (fun _ => false)).1.nodup (perm.nodup_iff.mpr nd)
      have recS := ih (small l ps) tiny K nds (fun v hv => inj v (sub v hv))
      refine (recS.bind (m := 3840*size s-4096*size (small l ps)) (target := Answer s) ?_).mono ?_
      · intro J sj ha
        obtain ⟨a,ans⟩ := ha
        by_cases hj : ∃ v, J v
        · obtain ⟨v,hv⟩ := hj
          have valid := fun u hu => inj u (sub u (sj u hu))
          have ar := rank_count nds (valid v hv) (ans v hv)
          have pay := gain perm good few orient ar
          let m := marked a ps
          have cert : ∀ u, J u → ∀ x ∈ keys s, m x = true → (wins u s x ↔ l = false) := by
            intro u hu x _ hx
            obtain ⟨gu,eu⟩ := ok u (sj u hu)
            exact certified (valid u hu) nd perm gu eu (ans u hu) x hx
          change 16*(size (small l ps) + size (reduce l m s)) ≤ 15*size s at pay
          have ndr : (keys (reduce l m s)).Nodup := by
            rw [keys_reduce]; exact nd.filter _
          have recR := ih (reduce l m s) (by change size _ < size s; omega) J ndr valid
          refine (recR.bind (m := 0) (target := Answer s) ?_).mono (by omega)
          intro L sl ansR
          obtain ⟨r,hr⟩ := ansR
          refine .leaf ⟨fun x => if m x then !l else r x, ?_⟩
          intro u hu x hx
          cases h : m x
          · have mem : x ∈ keys (reduce l m s) := by simp [keys_reduce,h,hx]
            simpa [h] using (hr u hu x mem).trans
              (wins_reduce u l m s (valid u (sl u hu)) nd (cert u (sl u hu)) x h)
          · simpa [h] using (cert u (sl u hu) x hx h).symm
        · exact emptyLeaf hj
      · have := sampleSize good
        omega
    · exact emptyLeaf ex

theorem heap_evaluation (s : Word) (nd : (keys s).Nodup) :
    Can injective (fun K => ∃ a : Test, ∀ w, K w →
      Sync.Same (masked w s a) (Sync.run [] (Sync.asOps w s))) (4096 * (keys s).length) := by
  apply (solve s injective nd (fun _ h => h)).bind (m := 0)
  intro K sub ha
  obtain ⟨a,ans⟩ := ha
  exact .leaf ⟨a,fun w hw => masked_correct nd (sub w hw) (ans w hw)⟩

end LinearMatroid.Offline
