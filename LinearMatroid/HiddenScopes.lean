import LinearMatroid.SparseScopes

/-! Two sparse masks suffice for a hidden induced rectangle. -/
namespace LinearMatroid.HiddenScopes
open Classical
noncomputable section
variable {A B : Type}

def covers (e : A → B → Prop) (rows : A → Prop) (s : List B) :=
  ∀ a, rows a → ∃ b ∈ s, e a b

/-- Thin one slot of a neighbourhood cover. Each remaining column
has a private row, so the induced matching bound applies. -/
theorem thin (e : A → B → Prop) (rows : A → Prop) (s : List B)
    (h : covers e rows s) :
    ∃ t : List B, t ⊆ s ∧ t.Nodup ∧ covers e rows t ∧
      ∀ b ∈ t, ∃ a, rows a ∧ e a b ∧ ∀ c ∈ t, e a c → c = b := by
  let good := fun t : List B => t ⊆ s ∧ covers e rows t
  have aux (n : Nat) (hex : ∃ t, good t ∧ t.length ≤ n) :
      ∃ t, good t ∧ ∀ u, good u → t.length ≤ u.length := by
    induction n with
    | zero =>
      obtain ⟨t,ht,le⟩ := hex
      exact ⟨t,ht,fun u _ => Nat.le_trans le (Nat.zero_le _)⟩
    | succ n ih =>
      by_cases g : ∃ t, good t ∧ t.length ≤ n
      · exact ih g
      obtain ⟨t,ht,le⟩ := hex
      refine ⟨t,ht,fun u hu => ?_⟩
      apply Classical.byContradiction; intro hlt
      exact g ⟨u,hu,by omega⟩
  obtain ⟨t,⟨sub,cov⟩,mn⟩ := aux s.length ⟨s,⟨fun _ h => h,h⟩,Nat.le_refl _⟩
  have essential (b : B) (hb : b ∈ t) : ¬ covers e rows (t.erase b) := by
    intro h'
    have le := mn _ ⟨fun _ hc => sub (List.mem_of_mem_erase hc),h'⟩
    rw [List.length_erase_of_mem hb] at le
    have := List.length_pos_of_mem hb
    omega
  have only (b : B) (hb : b ∈ t) : b ∉ t.erase b := by
    intro dup
    apply essential b hb
    intro a ha
    obtain ⟨c,hc,ec⟩ := cov a ha
    by_cases eq : c = b
    · exact ⟨b,dup,eq ▸ ec⟩
    exact ⟨c,(List.mem_erase_of_ne eq).mpr hc,ec⟩
  refine ⟨t, sub, ?_, cov, ?_⟩
  · clear mn cov sub essential
    induction t with
    | nil => simp
    | cons b t ih =>
      refine List.nodup_cons.mpr ⟨by simpa using only b (by simp), ih ?_⟩
      intro c hc
      have ne : b ≠ c := by
        intro eq
        subst c
        exact only b (by simp) (by simpa using hc)
      simpa [List.erase_cons_tail (show ¬ (b == c) = true by simpa using ne), Ne.symm ne] using only c (by simp [hc])
  · intro b hb
    apply Classical.byContradiction; intro bad
    apply essential b hb
    intro a ha
    obtain ⟨c,hc,ec⟩ := cov a ha
    by_cases eq : c = b
    · subst c
      apply Classical.byContradiction; intro no
      apply bad
      refine ⟨a,ha,ec,fun d hd ed => ?_⟩
      apply Classical.byContradiction; intro ne
      exact no ⟨d,(List.mem_erase_of_ne ne).mpr hd,ed⟩
    exact ⟨c,(List.mem_erase_of_ne eq).mpr hc,ec⟩

/-- The decoder tests adjacency to selected columns and then to selected
rows. It never tests membership in X or Y. The second pass groups rows
by their decoded price p, which can exceed their own true slot. -/
theorem decode (e : A → B → Prop) (X R : A → Prop) (Y C : B → Prop)
    (a p : A → Nat) (b q : B → Nat)
    (trueEdge : ∀ i j, X i → Y j → e i j → a i ≤ b j)
    (cols : ∀ j, C j → Y j) (rows : ∀ i, R i → X i)
    (first : ∀ i j, C j → e i j → p i ≤ b j)
    (last : ∀ i j, R i → e i j → p i ≤ q j)
    (colHit : ∀ i j, X i → Y j → e i j →
      ∃ z, C z ∧ e i z ∧ b z ≤ b j)
    (rowHit : ∀ i j, X i → Y j → e i j →
      ∃ w, R w ∧ e w j ∧ p i ≤ p w)
    (minAt : ∀ i j, C j → e i j → ∃ z, C z ∧ e i z ∧ p i = b z)
    (maxAt : ∀ i j, R i → e i j → ∃ w, R w ∧ e w j ∧ q j = p w)
    (i : A) (j : B) (hi : X i) (hj : Y j) (h : e i j) :
    a i ≤ p i ∧ p i ≤ q j ∧ q j ≤ b j := by
  obtain ⟨u,cu,eu,_⟩ := colHit i j hi hj h
  obtain ⟨z,cz,ez,pz⟩ := minAt i u cu eu
  obtain ⟨r,rr,er,pr⟩ := rowHit i j hi hj h
  obtain ⟨w,rw,ew,qw⟩ := maxAt r j rr er
  obtain ⟨v,cv,ev,bv⟩ := colHit w j (rows w rw) hj ew
  have := trueEdge i z hi (cols z cz) ez
  have := first w v cv ev
  have := last r j rr er
  omega

end
end LinearMatroid.HiddenScopes
