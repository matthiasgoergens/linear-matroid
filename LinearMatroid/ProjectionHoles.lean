import LinearMatroid.PairCert

/-! Projection unions after identifying parallel copies. -/
namespace LinearMatroid.ProjectionHoles
open Classical PairCert
noncomputable section
variable {α : Type} {E : Ground α}

def total (w : α → Nat) (S : Mask α) (xs : List α) :=
  (xs.map fun x => if S x then w x else 0).sum

theorem total_add (w : α → Nat) {S : Mask α} {x : α} (h : ¬ S x) :
    total w (add x S) E.xs = total w S E.xs + w x := by
  have aux (xs : List α) (d : xs.Nodup) :
      total w (add x S) xs = total w S xs + (if x ∈ xs then w x else 0) := by
    induction xs with
    | nil => simp [total]
    | cons y ys ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp d
      have v := ih d
      unfold total at *
      simp only [List.map_cons,List.sum_cons,v]
      by_cases e : y = x
      · subst y; simp [add,h,n]; omega
      · simp [add,e,Ne.symm e,Nat.add_assoc]
  simpa [E.full] using aux E.xs E.nd

structure Code (E : Ground α) where
  r : Nat
  pos : 0 < r
  w : α → Nat
  inj : ∀ x y, w x = w y → x = y
  c : Nat
  hole : Mask α → Prop
  size : ∀ S, hole S → card E S = r
  check : ∀ S, hole S → total w S E.xs = c

variable (F : Code E)

theorem avoid {x : α} {S T : Mask α} (s : ¬ T x) (sub : Sub S T)
    (h : F.hole (add x S)) : ¬ F.hole T := by
  intro t
  have n := fresh E (show ¬ S x from fun v => s (sub x v))
  have a := F.size _ h
  have b := F.size _ t
  have ex : ∃ y, T y ∧ ¬ S y := by
    apply Classical.byContradiction
    intro no
    have eq : S = T := by funext y; exact propext ⟨sub y,fun u => by grind⟩
    rw [eq] at n a
    omega
  obtain ⟨y,hy,ny⟩ := ex
  have eq : add y S = T := by
    apply Classical.byContradiction
    intro ne
    have := strict E (show Sub (add y S) T from fun z u =>
      u.elim (fun e => e ▸ hy) (sub z)) ne
    have := fresh E ny
    omega
  have u := F.check _ h
  have v := F.check _ t
  rw [← eq,total_add _ ny] at v
  rw [total_add _ (show ¬ S x from fun z => s (sub x z))] at u
  exact s ((F.inj y x (by omega)) ▸ hy)

def val (S : Mask α) := if F.hole S then F.r - 1 else min (card E S) F.r

theorem step (x : α) (S : Mask α) :
    val F S ≤ val F (add x S) ∧ val F (add x S) ≤ val F S + 1 := by
  by_cases s : S x
  · rw [show add x S = S by funext y; unfold add; grind]; omega
  have := fresh E s
  have a := F.size S
  have b := F.size (add x S)
  unfold val
  split <;> split <;> grind

theorem diminish (x : α) (S T : Mask α) (sub : Sub S T) :
    val F (add x T) + val F S ≤ val F (add x S) + val F T := by
  by_cases s : T x
  · rw [show add x T = T by funext y; unfold add; grind]
    have := step F x S
    omega
  by_cases eq : S = T
  · rw [eq]; omega
  have u := strict E sub eq
  have a := fresh E s
  have b := fresh E (show ¬ S x from fun v => s (sub x v))
  have c := F.size S
  have d := F.size T
  have e := F.size (add x S)
  have f := F.size (add x T)
  have g := avoid F s sub
  unfold val
  split <;> split <;> split <;> split <;> grind

def matroid : Rank α where
  r := val F
  step := step F
  diminish := diminish F
  zero := by
    have z (xs : List α) : sizeOfMask (fun _ => False) xs = 0 := by
      induction xs <;> simp_all [sizeOfMask,tally]
    have e : card E (fun _ => False) = 0 := z _
    have h := F.size (fun _ => False)
    have := F.pos
    unfold val
    split <;> grind

/-- Dual rank shifted up by the constant r. -/
def score (S : Mask α) := card E S + (matroid F).r (fun y => ¬ S y)

/-- All outside padding has arrived. Earlier parallel copies have
been identified with their originals. -/
def prior (B J early : Mask α) : Mask α := fun y => ¬ B y ∨ ¬ J y ∨ early y

theorem union_iff (B early : Mask α) (x : α) :
    (∃ J, Sub J B ∧ card E J ≤ F.r ∧
      score F (prior B J early) < score F (add x (prior B J early))) ↔
    ∃ H, F.hole H ∧ H x ∧ Sub H B ∧ ∀ y, H y → ¬ early y := by
  have localTest (S : Mask α) (small : card E (fun y => ¬ S y) ≤ F.r) :
      score F S < score F (add x S) ↔ ¬ S x ∧ F.hole (fun y => ¬ S y) := by
    by_cases s : S x
    · rw [show add x S = S by funext y; unfold add; grind]; simp [s]
    let T : Mask α := fun y => ¬ add x S y
    have eq : (fun y => ¬ S y) = add x T := by funext y; unfold T add; grind
    have n := fresh E (show ¬ T x by simp [T,add])
    rw [← eq] at n
    have a := F.size T
    have b := F.size (fun y => ¬ S y)
    have d := fresh E s
    change card E S + val F (fun y => ¬ S y) < card E (add x S) + val F T ↔ _
    unfold val
    split <;> split <;> grind
  constructor
  · rintro ⟨J,sub,n,h⟩
    have inc : Sub (fun y => ¬ prior B J early y) J := by unfold Sub prior; grind
    obtain ⟨u,v⟩ := (localTest _ (Nat.le_trans (CircuitQuota.mono inc E.xs) n)).mp h
    exact ⟨_,v,u,fun y a => sub y (inc y a), fun y a e => a (.inr (.inr e))⟩
  · rintro ⟨H,h,hx,sub,no⟩
    have eq : (fun y => ¬ prior B H early y) = H := by funext y; unfold prior Sub at *; grind
    refine ⟨H,sub,Nat.le_of_eq (F.size H h),(localTest _ (by rw [eq]; exact Nat.le_of_eq (F.size H h))).mpr ⟨?_,eq.symm ▸ h⟩⟩
    exact fun v => v.elim (fun a => a (sub x hx)) (fun a => a.elim (fun b => b hx) (no x hx))

/-- One extra tag makes every allowed edge have the same total.
Only the sums attained by edges need a tag. -/
def tagged (E : Ground α) (k : Nat) (w : α → Nat) (inj : ∀ x y, w x = w y → x = y)
    (c : Nat) (edge : Mask α → Prop) (tag : Mask α → α)
    (len : ∀ S, edge S → card E S = k)
    (out : ∀ S, edge S → ¬ S (tag S))
    (sum : ∀ S, edge S → total w S E.xs + w (tag S) = c) : Code E where
  r := k+1
  pos := Nat.zero_lt_succ _
  w := w
  inj := inj
  c := c
  hole H := ∃ S, edge S ∧ H = add (tag S) S
  size := by
    rintro _ ⟨S,h,rfl⟩
    rw [fresh E (out S h), len S h]
  check := by
    rintro _ ⟨S,h,rfl⟩
    rw [total_add _ (out S h), sum S h]

theorem maxima (B early : Mask α) (x : α) (edge : Mask α → Prop) (tag : Mask α → α)
    (holes : ∀ H, F.hole H ↔ ∃ S, edge S ∧ H = add (tag S) S)
    (rows : ∀ S, edge S → Sub (add (tag S) S) B)
    (late : ∀ S, edge S → ¬ early (tag S))
    (original : ∀ S, edge S → x ≠ tag S) :
    (∃ J, Sub J B ∧ card E J ≤ F.r ∧
      score F (prior B J early) < score F (add x (prior B J early))) ↔
    ∃ S, edge S ∧ S x ∧ ∀ y, S y → ¬ early y := by
  rw [union_iff]
  constructor
  · rintro ⟨H,h,hx,_,no⟩
    obtain ⟨S,e,rfl⟩ := (holes H).mp h
    exact ⟨S,e,hx.resolve_left (original S e),fun y u => no y (.inr u)⟩
  · rintro ⟨S,e,hx,no⟩
    exact ⟨_,(holes _).mpr ⟨S,e,rfl⟩,.inr hx,rows S e,
      fun y u => u.elim (fun a => a ▸ late S e) (no y)⟩

end
end LinearMatroid.ProjectionHoles
