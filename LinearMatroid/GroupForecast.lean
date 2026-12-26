import LinearMatroid.GapCode

/-! A causal code for late reports in a group. A rejected minimum
permanently removes one neighbouring group. See GROUP_FORECAST.md. -/
namespace LinearMatroid.GroupForecast
open GapCode
variable {ι : Type} [DecidableEq ι]

/-- Decode one unary message, dropping groups in the publicly
known order of currently available upper witnesses. -/
def read (live : List ι) (xs : List (ι × Nat)) (k : Nat) : Option (Nat × List ι) :=
  match xs with
  | [] => none
  | (i,z)::rest =>
    if i ∈ live then
      match k with
      | 0 => some (z,live)
      | m+1 => read (live.erase i) rest m
    else read live rest k

def keeps (p : ι → Nat) (all live : List ι) (b : Nat) :=
  ∀ i ∈ all, b ≤ p i → i ∈ live

omit [DecidableEq ι] in
theorem higher {p : ι → Nat} {all live : List ι} {a b : Nat}
    (h : keeps p all live a) (le : a ≤ b) : keeps p all live b :=
  fun i m t => h i m (Nat.le_trans le t)

theorem scan (p : ι → Nat) (all live : List ι) (l u : Nat)
    (xs : List (ι × Nat)) (keep : keeps p all live l)
    (sorted : xs.Pairwise (fun a b => a.2 ≤ b.2))
    (high : ∀ e ∈ xs, p e.1 ≤ e.2)
    (hit : ∃ e ∈ xs, e.1 ∈ all ∧ l ≤ p e.1 ∧ e.2 ≤ u) :
    ∃ k z after, read live xs k = some (z,after) ∧ l ≤ z ∧ z ≤ u ∧
      keeps p all after l ∧ k + after.length ≤ live.length := by
  induction xs generalizing live with
  | nil => simp at hit
  | cons e xs ih =>
    obtain ⟨i,v⟩ := e
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp sorted
    have cheap : v ≤ u := by
      obtain ⟨a,m,_,_,t⟩ := hit
      rcases List.mem_cons.mp m with rfl|m
      · exact t
      · exact Nat.le_trans (ord _ m) t
    have go (bad : i ∉ live ∨ v < l) :
        ∃ e ∈ xs, e.1 ∈ all ∧ l ≤ p e.1 ∧ e.2 ≤ u := by
      obtain ⟨e,m,a,b,d⟩ := hit
      rcases List.mem_cons.mp m with rfl|m
      · have le : l ≤ v := Nat.le_trans b (high _ (by simp))
        exact False.elim (bad.elim (fun h => h (keep _ a b)) (Nat.not_lt_of_ge le))
      · exact ⟨e,m,a,b,d⟩
    have ht := fun e h => high e (List.mem_cons_of_mem (i,v) h)
    by_cases m : i ∈ live
    · by_cases small : v < l
      · have pv : p i ≤ v := high (i,v) (by simp)
        have safe : keeps p all (live.erase i) l := by
          intro j a b
          have ne : j ≠ i := by intro eq; subst j; omega
          exact (List.mem_erase_of_ne ne).mpr (keep j a b)
        obtain ⟨k,z,t,d,h,g,w,c⟩ := ih _ safe tail ht (go (.inr small))
        have := List.length_erase_of_mem m
        have : 0 < live.length := List.length_pos_of_mem m
        exact ⟨k+1,z,t,by simp [read,m,d],h,g,w,by omega⟩
      · exact ⟨0,v,live,by simp [read,m],by omega,cheap,keep,by omega⟩
    · obtain ⟨k,z,t,d,h,g,w,c⟩ := ih _ keep tail ht (go (.inl m))
      exact ⟨k,z,t,by simp [read,m,d],h,g,w,c⟩

end LinearMatroid.GroupForecast

namespace LinearMatroid.GroupForecast
open GapCode
variable {ι : Type} [DecidableEq ι]

structure Request (ι : Type) where
  lo : Nat
  hi : Nat
  xs : List (ι × Nat)

def allowed (p : ι → Nat) (all : List ι) (q : Nat) (r : Request ι) :=
  r.lo ≤ q ∧ q ≤ r.hi ∧ r.xs.Pairwise (fun a b => a.2 ≤ b.2) ∧
  (∀ e ∈ r.xs, p e.1 ≤ e.2) ∧
  ∃ e ∈ r.xs, e.1 ∈ all ∧ r.lo ≤ p e.1 ∧ e.2 ≤ r.hi

/-- The first bit can request the previous record lower endpoint.
The decoder learns the actual interval from the forecast rank. -/
inductive Replay : List ι → Nat → List (Request ι) → Bits → Prop
  | done (live b) : Replay live b [] []
  | reuse {live b r rs bits} : r.lo ≤ b → b ≤ r.hi →
      Replay live b rs bits → Replay live b (r::rs) (false::bits)
  | fresh {live b r rs bits k z after} : read live r.xs k = some (z,after) →
      r.lo ≤ z → z ≤ r.hi → Replay after r.lo rs bits →
      Replay live b (r::rs) (true::(unary k ++ bits))

theorem code (p : ι → Nat) (all live : List ι) (b q : Nat)
    (rs : List (Request ι)) (keep : keeps p all live b) (le : b ≤ q)
    (ok : ∀ r ∈ rs, allowed p all q r) :
    ∃ bits, Replay live b rs bits ∧ bits.length ≤ live.length + 2*rs.length := by
  induction rs generalizing live b with
  | nil => exact ⟨[],.done _ _,by simp⟩
  | cons r rs ih =>
    obtain ⟨l,h,s,t,w⟩ := ok r (by simp)
    have rest := fun a m => ok a (List.mem_cons_of_mem r m)
    by_cases old : r.lo ≤ b
    · obtain ⟨v,d,c⟩ := ih _ _ keep le rest
      exact ⟨_,.reuse old (Nat.le_trans le h) d,by simp only [List.length_cons]; omega⟩
    · obtain ⟨k,z,after,d,u,v,a,c⟩ := scan p all live r.lo r.hi r.xs
        (higher keep (by omega)) s t w
      obtain ⟨bits,run,bill⟩ := ih _ _ a l rest
      have un (j : Nat) : (unary j).length = j+1 := by induction j <;> simp [unary, *]
      exact ⟨_,.fresh d u v run,by simp only [List.length_cons,List.length_append,un]; omega⟩

theorem low (l u z best q : Nat) (hit : l ≤ z) (maximal : z ≤ best)
    (bound : best ≤ q) (top : q ≤ u) : l ≤ best ∧ best ≤ u := by omega

/-- The same crossing works with hidden prices between the ranks.
Only the old report must supply a known point z in the new one. -/
theorem split (l u a b p q z : Nat)
    (prices : a ≤ p ∧ p ≤ q ∧ q ≤ b)
    (both : l ≤ a ∧ b ≤ u) (hit : l ≤ z ∧ z ≤ u) :
    (l ≤ q ∧ q ≤ u) ∧ ((z ≤ p ∧ z ≤ q) ∨ (p ≤ z ∧ l ≤ p ∧ z ≤ u)) := by omega

end LinearMatroid.GroupForecast
