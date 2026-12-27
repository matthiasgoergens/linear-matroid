import LinearMatroid.ExchangeSaturation

/-! Paying for two tests with a bipartite cover. -/
namespace LinearMatroid.WitnessCut
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation
noncomputable section
variable {α : Type}

def count (l : List α) (s : Mask α) := (l.filter fun x => decide (s x)).length

def both (A B : α → α → Prop) (U V : Mask α) (y : α) :=
  (∃ x, U x ∧ A x y) ∧ (∃ z, V z ∧ B z y)

/-- Row deletions L,R and the two copies C,D of each outsider. -/
structure Covers (A B : α → α → Prop) (L R C D : Mask α) : Prop where
  bridge : ∀ y, C y ∨ D y
  first : ∀ x y, A x y → L x ∨ C y
  second : ∀ x y, B x y → R x ∨ D y

def keep (L R : Mask α) : Mask α := fun x => ¬L x ∧ ¬R x

theorem blocked {A B : α → α → Prop} {L R C D : Mask α}
    (c : Covers A B L R C D) {y : α}
    (e : both A B (keep L R) (keep L R) y) : C y ∧ D y := by
  obtain ⟨⟨x,h,a⟩,⟨z,g,b⟩⟩ := e
  exact ⟨(c.first _ _ a).resolve_left h.1,(c.second _ _ b).resolve_left g.2⟩

/-- The best cover given two sets of row deletions. -/
theorem realise (A B : α → α → Prop) (L R : Mask α) :
    ∃ C D, Covers A B L R C D ∧ ∀ y, C y ∧ D y ↔
      both A B (fun x => ¬L x) (fun x => ¬R x) y := by
  let C := fun y => ∃ x, ¬L x ∧ A x y
  let D := fun y => ¬C y ∨ ∃ z, ¬R z ∧ B z y
  refine ⟨C,D,⟨?_,?_,?_⟩,?_⟩
  · intro y; exact or_iff_not_imp_left.mpr fun h => Or.inl h
  · intro x y a; exact or_iff_not_imp_left.mpr fun h => ⟨x,h,a⟩
  · intro x y b; exact or_iff_not_imp_left.mpr fun h => Or.inr ⟨x,h,b⟩
  · intro y
    exact ⟨fun h => ⟨h.1,h.2.resolve_left (not_not.mpr h.1)⟩,
      fun h => ⟨h.1,Or.inr h.2⟩⟩

theorem rebate (ys : List α) (C D : Mask α) (bridge : ∀ y, C y ∨ D y) :
    count ys C + count ys D = ys.length + count ys (fun y => C y ∧ D y) := by
  induction ys with
  | nil => simp [count]
  | cons y ys ih =>
    have := bridge y
    by_cases c : C y <;> by_cases d : D y <;>
      simp [count,c,d] at * <;> omega

theorem rows (xs : List α) (L R : Mask α) :
    xs.length ≤ count xs (keep L R) + count xs L + count xs R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases c : L x <;> by_cases d : R x <;>
      simp [count,keep,c,d] at * <;> omega

private theorem injectCount (E : α → α → Prop) (S T : Mask α)
    (xs ys : List α) (nd : xs.Nodup)
    (existsY : ∀ x, S x → ∃ y, E x y)
    (inj : ∀ x z y, E x y → E z y → x = z)
    (mem : ∀ x y, E x y → y ∈ ys ∧ T y) :
    count xs S ≤ count ys T := by
  suffices ∃ zs : List α, zs.Nodup ∧ zs.length = count xs S ∧
      ∀ y ∈ zs, ∃ x ∈ xs, E x y by
    obtain ⟨zs,d,e,h⟩ := this
    rw [← e]
    apply d.length_le_of_subset
    intro y hy
    obtain ⟨x,_,a⟩ := h y hy
    exact List.mem_filter.mpr ⟨(mem _ _ a).1,decide_eq_true (mem _ _ a).2⟩
  induction xs with
  | nil => exact ⟨[],by simp,by simp [count],by simp⟩
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨zs,t,e,h⟩ := ih d
    by_cases w : S x
    · obtain ⟨y,a⟩ := existsY x w
      refine ⟨y::zs,List.nodup_cons.mpr ⟨?_,t⟩,by simp [e,count,w],?_⟩
      · intro m
        obtain ⟨z,j,b⟩ := h y m
        exact n ((inj _ _ _ b a) ▸ j)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|m
        · exact ⟨x,by simp,a⟩
        · obtain ⟨z,j,b⟩ := h _ m
          exact ⟨z,by simp [j],b⟩
    · refine ⟨zs,t,by simp [e,count,w],?_⟩
      intro y hy
      obtain ⟨z,j,b⟩ := h _ hy
      exact ⟨z,by simp [j],b⟩

theorem certificate {M : Rank α} {q : Order α} {P : α → α → Prop}
    (F : α → α → Prop) (p : Order α) (hp : respects F p)
    (hq : respects P q) (sub : ∀ x y, P x y → F x y)
    (fixed : ∀ t, respects F t → ∀ x, win M t x ↔ win M p x)
    (xs ys : List α) (nd : xs.Nodup) (outs : ∀ y, ¬win M p y → y ∈ ys)
    (L R C D : Mask α)
    (cover : Covers (fun x y => win M p x ∧ edge M P x y ∧ q.pos y < q.pos x)
      (fun x y => win M p x ∧ F x y ∧ q.pos y < q.pos x) L R C D)
    (score : α → Nat)
    (hi : ∀ x, win M p x ∧ keep L R x → q.pos x < score x)
    (attain : ∀ y, 0 < score y →
      ∃ z, (win M p z ∧ keep L R z) ∧ (z = y ∨ F z y) ∧ score y = q.pos z + 1)
    (mono : ∀ x y, F x y → score x ≤ score y) (k : Nat) :
    xs.length + k * ys.length +
      k * count xs (fun x => keep L R x ∧ ExchangeSaturation.extra M p q x) ≤
      count xs (keep L R) + count xs L + count xs R + k * (count ys C + count ys D) := by
  obtain ⟨E,h,i,g⟩ := targets F p hp hq sub fixed _ score hi attain mono
  have e : count xs (fun x => keep L R x ∧ ExchangeSaturation.extra M p q x) ≤
      count ys (fun y => C y ∧ D y) := by
    refine injectCount E _ _ xs ys nd (fun x a => h x ⟨a.2.1,a.1⟩ a.2) i ?_
    intro x y a
    obtain ⟨⟨w,s⟩,_,no,u,v,z,⟨w',s'⟩,f,l⟩ := g _ _ a
    exact ⟨outs _ no,blocked cover ⟨⟨x,s,w,u,v⟩,⟨z,s',w',f,Nat.lt_of_lt_of_le v l⟩⟩⟩
  rw [rebate ys C D cover.bridge,Nat.mul_add]
  have := Nat.mul_le_mul_left k e
  have := rows xs L R
  omega

end
end LinearMatroid.WitnessCut
