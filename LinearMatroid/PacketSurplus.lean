import LinearMatroid.JointPrice
import LinearMatroid.SampleCut

/-! Sample keys with overlapping predecessor sets. Each sampled
target that still passes gives one step of a joint promotion run. -/
namespace LinearMatroid.PacketSurplus
open Classical Freeze Promotion SampleCut
noncomputable section
variable {α : Type} (M : Rank α) (D : Mask α) (R : α → Mask α)

def earlier (S : Mask α) (t : List α) : Mask α :=
  fun z => ∃ y ∈ t, D y ∧ S y ∧ (z = y ∨ R y z)

def liveTarget (S : Mask α) (x : α) (t : List α) :=
  D x ∧ let a := join (R x) (earlier D R S t)
        M.r a < M.r (add x a)

theorem safe (S : Mask α) (x : α) (t : List α)
    (sub : Sub (R x) (seen allItems t))
    (prev : ∀ y ∈ t, D y → Sub (R y) (seen allItems t))
    (dx : D x) (win : takeItem M allItems x t) : liveTarget M D R S x t := by
  refine ⟨dx,Rank.smaller ?_ win.2⟩
  intro z hz
  rcases hz with h | ⟨y,hy,d,_,rfl|h⟩
  · exact sub z h
  · exact ⟨hy,trivial⟩
  · exact prev y hy d z h

theorem run (S : Mask α) (t : List α) :
    ∃ l, Run M D R l ∧ Sub (past R l) (earlier D R S t) ∧
      l.length = tally (fun x u => S x ∧ liveTarget M D R S x u) t := by
  induction t with
  | nil => exact ⟨[],.nil,by simp [Sub,past],rfl⟩
  | cons x t ih =>
    obtain ⟨l,h,s,e⟩ := ih
    have grow : Sub (past R l) (earlier D R S (x::t)) := by
      intro z hz
      obtain ⟨y,hy,v⟩ := s z hz
      exact ⟨y,List.mem_cons_of_mem x hy,v⟩
    rw [tally]
    split
    next ok =>
      obtain ⟨sx,dx,w⟩ := ok
      have a : Sub (join (past R l) (R x)) (join (R x) (earlier D R S t)) := by
        intro z hz
        exact hz.elim (fun h => .inr (s z h)) Or.inl
      refine ⟨x::l,.cons h dx (Rank.smaller a w),?_,by simp [e,Nat.add_comm]⟩
      intro z hz
      rcases hz with hz|⟨y,hy,v⟩
      · rcases List.mem_cons.mp hz with rfl|mem
        · exact ⟨z,by simp,dx,sx,.inl rfl⟩
        · exact grow z (.inl mem)
      · rcases List.mem_cons.mp hy with rfl|mem
        · exact ⟨y,by simp,dx,sx,.inr v⟩
        · exact grow z (.inr ⟨y,mem,v⟩)
    next => exact ⟨l,h,grow,by omega⟩

theorem fairBound (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (k : Nat) (bound : ∀ l, Run M D R l → l.length ≤ k) :
    mass xs (fun S => tally (liveTarget M D R S) xs) ≤ 2 * (2^xs.length * k) := by
  have own (S : Mask α) (x : α) (t : List α) (hx : x ∉ t) :
      liveTarget M D R (SampleCut.flip x S) x t = liveTarget M D R S x t := by
    have same : earlier D R (SampleCut.flip x S) t = earlier D R S t := by
      funext z
      simp only [earlier,SampleCut.flip]
      grind
    simp only [liveTarget,same]
  rw [twice xs full _ own xs nd]
  suffices ∀ (ys : List α) (f : Mask α → Nat), (∀ S, f S ≤ k) →
      mass ys f ≤ 2^ys.length * k by
    apply Nat.mul_le_mul_left
    apply this
    intro S
    obtain ⟨l,h,_,e⟩ := run M D R S xs
    rw [← e]
    exact bound l h
  intro ys
  induction ys with
  | nil => intro f h; simpa [mass] using h (fun _ => False)
  | cons y ys ih =>
    intro f h
    have := ih f h
    have := ih (fun S => f (SampleCut.flip y S)) (fun S => h _)
    rw [mass,List.length_cons,Nat.pow_succ,Nat.mul_right_comm]
    omega

end
end LinearMatroid.PacketSurplus
