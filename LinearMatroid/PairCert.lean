import LinearMatroid.Redirect
import LinearMatroid.CircuitQuota

/-! Encoding uniform hypergraphs by circuit-hyperplanes consisting of pairs. -/
namespace LinearMatroid.PairCert
open Classical
noncomputable section
variable {α : Type}

structure Ground (α : Type) where
  xs : List α
  nd : xs.Nodup
  full : ∀ x, x ∈ xs

def card (E : Ground α) (S : Mask α) := sizeOfMask S E.xs

theorem fresh (E : Ground α) {S : Mask α} {x : α} (h : ¬ S x) :
    card E (add x S) = card E S + 1 := by
  have aux (xs : List α) (d : xs.Nodup) :
      sizeOfMask (add x S) xs = sizeOfMask S xs + (if x ∈ xs then 1 else 0) := by
    induction xs with
    | nil => simp [sizeOfMask,tally]
    | cons y ys ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp d
      have v := ih d
      unfold sizeOfMask at *
      rw [tally,tally,v]
      by_cases e : y = x
      · subst y; simp [add,h,n]; omega
      · simp [add,e,Ne.symm e,Nat.add_assoc]
  simpa [card,E.full] using aux E.xs E.nd

theorem strict (E : Ground α) {S T : Mask α} (sub : Sub S T) (ne : S ≠ T) :
    card E S < card E T := by
  have ex : ∃ x, T x ∧ ¬ S x := by
    apply Classical.byContradiction
    intro no
    exact ne (funext fun x => propext ⟨sub x,fun v => by
      by_cases u : S x
      · exact u
      · exact False.elim (no ⟨x,v,u⟩)⟩)
  obtain ⟨x,t,s⟩ := ex
  rw [Nat.lt_iff_add_one_le,← fresh E s]
  exact CircuitQuota.mono (fun y u => u.elim (fun e => e ▸ t) (sub y)) E.xs

structure Family (E : Ground α) where
  r : Nat
  pos : 0 < r
  mate : α → α
  diff : ∀ x, mate x ≠ x
  inv : ∀ x, mate (mate x) = x
  hole : Mask α → Prop
  size : ∀ S, hole S → card E S = r
  closed : ∀ S, hole S → ∀ x, S x → S (mate x)

variable {E : Ground α} (F : Family E)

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

theorem avoid {x : α} {S T : Mask α} (s : ¬ T x) (sub : Sub S T)
    (h : F.hole (add x S)) : ¬ F.hole T := by
  intro t
  have m := F.closed _ h x (.inl rfl)
  have v := F.closed _ t _ (sub _ (m.resolve_left (F.diff x)))
  rw [F.inv] at v
  exact s v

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

theorem detect {x : α} {S : Mask α} (absent : ¬ S x) (small : card E S < F.r) :
    ¬ SwapLink.wins (matroid F) x S ↔ F.hole (add x S) := by
  have := fresh E absent
  have a := F.size S
  have b := F.size (add x S)
  change ¬ val F S < val F (add x S) ↔ _
  unfold val
  split <;> split <;> grind


/-- In the transcript each dummy precedes just its own real label. -/
def paired (real : Mask α) (u v : α) := real v ∧ u = F.mate v

theorem insertBound (x : α) (S : Mask α) :
    card E (add x S) ≤ card E S + 1 := by
  by_cases e : S x
  · rw [show add x S = S by funext v; unfold add; grind]; omega
  · exact Nat.le_of_eq (fresh E e)

theorem coverBound (real : Mask α) (x : α) (xs : List α) :
    card E (Redirect.cover (paired F real) x (fun v => v ∈ xs)) ≤ 1 + 2*xs.length := by
  induction xs with
  | nil =>
    have z (ys : List α) : sizeOfMask (fun _ => False) ys = 0 := by
      induction ys <;> simp_all [sizeOfMask,tally]
    have b := insertBound (E:=E) (F.mate x) (fun _ => False)
    have u : Sub (Redirect.cover (paired F real) x (fun v => v ∈ []))
        (add (F.mate x) (fun _ => False)) := by
      simp [Sub,Redirect.cover,paired,add]
    have t : card E (fun _ => False) = 0 := z _
    exact Nat.le_trans (CircuitQuota.mono u E.xs) (by simp [t] at b; simpa [card] using b)
  | cons y ys ih =>
    let S := Redirect.cover (paired F real) x (fun v => v ∈ ys)
    have u : Sub (Redirect.cover (paired F real) x (fun v => v ∈ y::ys))
        (add y (add (F.mate y) S)) := by
      unfold Sub Redirect.cover paired add S
      simp only [Redirect.cover,paired,List.mem_cons]
      grind
    have b := insertBound (E:=E) (F.mate y) S
    have c := insertBound (E:=E) y (add (F.mate y) S)
    change card E S ≤ _ at ih
    refine Nat.le_trans (CircuitQuota.mono u E.xs) ?_
    change card E (add y (add (F.mate y) S)) ≤ _
    rw [List.length_cons]; omega

/-- Any successful redirection hits a hole. Every other real label of
that hole must itself be one of the nominated cheaper endpoints. -/
theorem encode (real : Mask α) (flip : ∀ v, real v → ¬real (F.mate v))
    (x : α) (xs : List α) (k : Nat) (rank : F.r = 2*(k+1)) (len : xs.length ≤ k)
    (absent : ¬ Redirect.cover (paired F real) x (fun v => v ∈ xs) x) :
    let S := Redirect.cover (paired F real) x (fun v => v ∈ xs)
    (¬SwapLink.wins (matroid F) x S ↔ F.hole (add x S)) ∧
    (∀ v, add x S v → real v → v ≠ x → v ∈ xs) := by
  have b := coverBound F real x xs
  refine ⟨detect F absent (by omega),?_⟩
  intro v hv r n
  rcases hv.resolve_left n with ⟨a,e⟩ | ⟨u,m,e|⟨a,e⟩⟩
  · exact False.elim (flip x a (e ▸ r))
  · exact e.symm ▸ m
  · exact False.elim (flip u a (e ▸ r))

end
end LinearMatroid.PairCert
