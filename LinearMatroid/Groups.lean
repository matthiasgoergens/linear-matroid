import Std

namespace LinearMatroid.Offline
abbrev Weight := Nat → Nat
abbrev Test := Nat → Bool
abbrev IDs := List Nat
def agrees (w v : Weight) (xs : IDs) :=
  ∀ x ∈ xs, ∀ y ∈ xs, (w x ≤ w y ↔ v x ≤ v y)

def cheap (v : Weight) (t : Nat) : Test := fun x => decide (v x < t)

structure Group where
  xs : IDs
  rs : IDs
  pick : Test → IDs

def hits (l : Bool) (a : Test) : Test := fun x => a x == !l

structure Good (l : Bool) (v : Weight) (g : Group) : Prop where
  sub : g.rs.Sublist g.xs
  lo : g.xs.length ≤ 4*g.rs.length + 3
  hi : 4*g.rs.length ≤ g.xs.length + 3
  scale : ∀ t, if l then g.xs.countP (cheap v t) ≤ 4*g.rs.countP (cheap v t)
                else 4*g.rs.countP (cheap v t) ≤ g.xs.countP (cheap v t)
  part : ∀ a, (g.pick a).Sublist g.xs
  many : ∀ a, 4*g.rs.countP (hits l a) ≤ (g.pick a).length + 6
  link : ∀ a x, x ∈ g.pick a → ∃ y ∈ g.rs, a y = !l ∧
    (if l then v x ≤ v y else v y ≤ v x)

private theorem extreme (l : Bool) (w : Weight) (xs : IDs) (ne : xs ≠ []) :
    ∃ y ∈ xs, ∀ x ∈ xs, if l then w x ≤ w y else w y ≤ w x := by
  -- order temporarily reversed by caller when selecting the maximum
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    by_cases h : xs = []
    · subst xs; exact ⟨z, by simp, by simp⟩
    obtain ⟨y,hy,ey⟩ := ih h
    by_cases hz : if l then w z ≤ w y else w y ≤ w z
    · exact ⟨y, by simp [hy], fun x hx => by
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hz
        · exact ey x hx⟩
    refine ⟨z, by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · simp
    have := ey x hx
    cases l <;> simp at * <;> omega

def rel (l : Bool) (w : Weight) (x y : Nat) := if l then w y ≤ w x else w x ≤ w y

theorem grouped (l : Bool) (w : Weight) (xs : IDs) (sorted : xs.Pairwise (rel l w)) :
    ∃ g : Group, g.xs = xs ∧ ∀ v, agrees w v xs → Good l v g := by
  induction xs using WellFounded.induction (measure List.length).wf with
  | _ xs ih =>
    by_cases short : xs.length < 4
    · cases l
      · refine ⟨⟨xs, [], fun _ => []⟩, rfl, fun v _ => ?_⟩
        constructor <;> simp <;> omega
      · by_cases ne : xs = []
        · subst xs
          refine ⟨⟨[], [], fun _ => []⟩, rfl, fun v _ => ?_⟩
          constructor <;> simp
        obtain ⟨y,hy,ey⟩ := extreme false w xs ne
        refine ⟨⟨xs,[y],fun a => if a y = false then [y] else []⟩, rfl, ?_⟩
        intro v av
        have e : ∀ x ∈ xs, v y ≤ v x := fun x hx =>
          (av y hy x hx).mp (by simpa using ey x hx)
        have pos : 0 < xs.length := List.length_pos_iff.mpr ne
        constructor
        · exact List.singleton_sublist.mpr hy
        · simp; omega
        · simp; omega
        · intro t
          have := List.countP_le_length (l := xs) (p := cheap v t)
          by_cases ht : v y < t
          · simp [cheap,ht] at *; omega
          · have he : xs.countP (cheap v t) = 0 := by
              apply List.countP_eq_zero.mpr
              intro x hx
              have := e x hx
              simp [cheap]; omega
            simp [he]
        · intro a; dsimp; split <;> simp [hy]
        · intro a; cases h : a y <;> simp [hits,h]
        · intro a x hx; dsimp at hx; split at hx
          · simp at hx; subst x; simp_all
          · contradiction
    let u := xs.take 4
    let r := xs.drop 4
    have split : u ++ r = xs := List.take_append_drop _ _
    have len : u.length = 4 := by simp [u]; omega
    obtain ⟨y,hy,ey⟩ := extreme (!l) w u (by intro h; simp [h] at len)
    obtain ⟨g,hg,good⟩ := ih r (by change r.length < xs.length; simp [r]; omega) (by rw [←split] at sorted; exact (List.pairwise_append.mp sorted).2.1)
    refine ⟨⟨u ++ g.xs, y :: g.rs, fun a =>
      if a y = !l then y :: g.xs else g.pick a⟩, by simp [hg,split], ?_⟩
    intro v av
    rw [← split] at av
    have H := good v (fun i hi j hj => av i (by simp [hi]) j (by simp [hj]))
    have ext : ∀ x ∈ u, if l then v y ≤ v x else v x ≤ v y := by
      intro x hx
      have e := ey x hx
      have a := av x (by simp [hx]) y (by simp [hy])
      have b := av y (by simp [hy]) x (by simp [hx])
      cases l <;> simp at e ⊢ <;> omega
    constructor
    · exact (List.singleton_sublist.mpr hy).append H.sub
    · simp only [List.length_append, List.length_cons]; have := H.lo; omega
    · simp only [List.length_append, List.length_cons]; have := H.hi; omega
    · intro t
      have old := H.scale t
      simp only [List.countP_append, List.countP_cons]
      have hle := List.countP_le_length (l := u) (p := cheap v t)
      cases l <;> simp only [Bool.false_eq_true, ite_false, ite_true] at old ⊢
      · by_cases ht : v y < t
        · have he : u.countP (cheap v t) = u.length := by
            apply List.countP_eq_length.mpr
            intro x hx
            have := ext x hx
            simp [cheap] at *; omega
          split <;> omega
        · simp [cheap, ht] at *; omega
      · by_cases ht : v y < t
        · simp [cheap, ht] at *; omega
        · have he : u.countP (cheap v t) = 0 := by
            apply List.countP_eq_zero.mpr
            intro x hx
            have := ext x hx
            simp [cheap] at *; omega
          split <;> omega
    · intro a
      dsimp
      split
      · exact (List.singleton_sublist.mpr hy).append (List.Sublist.refl g.xs)
      · exact (H.part a).trans (List.sublist_append_right _ _)
    · intro a
      have hh := H.many a
      have hc := List.countP_le_length (l := g.rs) (p := hits l a)
      have hi := H.hi
      simp only [List.countP_cons, hits, beq_iff_eq] at hh hc ⊢
      split <;> simp only [List.length_cons, Nat.add_zero] <;> omega
    · intro a x hx
      dsimp at hx
      split at hx
      · refine ⟨y, by simp, by assumption, ?_⟩
        rcases List.mem_cons.mp hx with rfl|hx
        · simp
        rw [hg] at hx
        rw [← split] at sorted
        have e := (List.pairwise_append.mp sorted).2.2 y hy x hx
        have a := av x (by simp [hx]) y (by simp [hy])
        have b := av y (by simp [hy]) x (by simp [hx])
        cases l <;> simp [rel] at e ⊢ <;> omega
      · obtain ⟨z,hz,ha,hx⟩ := H.link a x hx
        exact ⟨z, by simp [hz], ha, hx⟩

theorem group (l : Bool) (w : Weight) (xs : IDs) :
    ∃ g : Group, g.xs.Perm xs ∧ ∀ v, agrees w v xs → Good l v g := by
  let le := fun x y => if l then decide (w y ≤ w x) else decide (w x ≤ w y)
  have h : (xs.mergeSort le).Pairwise (rel l w) := by
    have hp := List.pairwise_mergeSort (le := le)
      (by intros; cases l <;> simp [le] at * <;> omega)
      (by intros; cases l <;> simp [le] <;> omega) xs
    unfold rel; cases l <;> simpa [le] using hp
  obtain ⟨g,hg,G⟩ := grouped l w _ h
  have perm := List.mergeSort_perm xs le
  exact ⟨g, hg.symm ▸ perm, fun v a => G v (fun x hx y hy =>
    a x (perm.subset hx) y (perm.subset hy))⟩

end LinearMatroid.Offline
