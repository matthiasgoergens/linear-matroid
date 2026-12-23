import LinearMatroid.TwoCompile

/-! All feasible cardinalities, including infeasibility detection,
are determined without querying any priority. -/
namespace LinearMatroid.TwoCompile
open TwoExchange Offline Decision

def viable : Tree → Bool
  | .leaf _ => true
  | .join s t => viable s && viable t
  | .quota l u s => viable s && decide (max l (lower s) ≤ min u (upper s))

theorem range {s : Tree} (ok : viable s = true) : lower s ≤ upper s := by
  induction s with
  | leaf => exact Nat.zero_le _
  | join a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Nat.add_le_add (ih l) (jh r)
  | quota l u s => exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem viable_of_fits {s : Tree} {b : Bag} (h : Fits s b) : viable s = true := by
  induction s generalizing b with
  | leaf => rfl
  | join a b ih jh =>
    obtain ⟨_,_,x,y,_⟩ := h
    exact Bool.and_eq_true_iff.mpr ⟨ih x,jh y⟩
  | quota l u s ih =>
    have e := bounds h
    exact Bool.and_eq_true_iff.mpr ⟨ih h.1,decide_eq_true (Nat.le_trans e.1 e.2)⟩

theorem feasible_iff (s : Tree) (k : Nat) :
    (∃ b, Basis s k b) ↔ viable s = true ∧ lower s ≤ k ∧ k ≤ upper s := by
  constructor
  · rintro ⟨b,h,e⟩
    rw [←e]
    exact ⟨viable_of_fits h,bounds h⟩
  intro h
  induction s generalizing k with
  | leaf x =>
    simp only [lower,upper] at h
    by_cases e : k = 0
    · exact ⟨[],.inl rfl,e.symm⟩
    · exact ⟨[x],.inr rfl,show 1=k by omega⟩
  | join a b ih jh =>
    simp only [viable,Bool.and_eq_true,lower,upper] at h
    obtain ⟨⟨ha,hb⟩,lo,hi⟩ := h
    have l := range ha
    have r := range hb
    let i := max (lower a) (k - upper b)
    obtain ⟨x,hx,ex⟩ := ih i ⟨ha,by dsimp [i]; omega⟩
    obtain ⟨y,hy,ey⟩ := jh (k-i) ⟨hb,by dsimp [i]; omega⟩
    exact ⟨x++y,⟨x,y,hx,hy,.refl _⟩,by rw [List.length_append,ex,ey]; dsimp [i]; omega⟩
  | quota l u s ih =>
    simp only [viable,Bool.and_eq_true,lower,upper] at h
    obtain ⟨b,hb,e⟩ := ih k ⟨h.1.1,by omega⟩
    exact ⟨b,⟨hb,by omega⟩,e⟩

theorem maximum_of_solver (C : Nat) (solve : ∀ s : Two.Tree, (Two.ids s).Nodup → Two.size s = 0 →
    Can injective (Two.Exact s) (C*(Two.ids s).length))
    (s : Tree) (nd : (labels s).Nodup) (ok : viable s = true) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ C*(labels s).length ∧
      ∀ w, Optimal s (upper s) w ((labels s).filter (execute w c)) :=
  of_solver C solve s _ nd ((feasible_iff s _).mpr ⟨ok,range ok,Nat.le_refl _⟩)

end LinearMatroid.TwoCompile
