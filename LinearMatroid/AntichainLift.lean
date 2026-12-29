import LinearMatroid.ConnectedAntichain

/-! Enlarging a connected antichain by a whole boundary of a changed
context. The local witness survives at the original prefix. -/
namespace LinearMatroid.AntichainLift
open ConnectedAntichain SwapLink
variable {α : Type} {M : Rank α} {A B K D S : Mask α}

def cut (A S : Mask α) : Mask α := fun z => A z ∧ S z

def embedded (M : Rank α) (K A S : Mask α) (x y : α) :=
  A x ∧ A y ∧ wins M x (join K (cut A S)) ∧
    ¬ wins M x (add y (join K (cut A S)))

/-- A change upon toggling b in a face of the new cube provides
an internal edge back to the original set. -/
theorem attach {F : Mask α} {b : α} (ab : Sub A B) (nb : ¬ A b)
    (bb : B b) (fb : Sub F B) (fa : ∀ z, F z → ¬ A z) (nf : ¬ F b)
    (change : ¬ agrees M A (join K F) (add b (join K F))) :
    ∃ x, A x ∧ pair M K B x b := by
  apply Classical.byContradiction
  intro no
  apply change
  intro x ax T sub nt
  have e : join (add b (join K F)) T = add b (join (join K F) T) := by
    funext z; simp [join,add,or_assoc]
  rw [e]
  refine ⟨fun w => ?_,fun w => Rank.smaller (fun _ h => Or.inr h) w⟩
  apply Classical.byContradiction
  intro l
  have eq : join K (join F T) = join (join K F) T := by
    funext z; simp [join,or_assoc]
  refine no ⟨x,ax,ab x ax,bb,by grind,join F T,fun z u =>
    u.elim (fb z) (fun t => ab z (sub z t)),?_,?_,?_⟩
  · exact fun u => u.elim (fun h => fa x h ax) nt
  · exact fun u => u.elim nf (fun t => nb (sub b t))
  · rw [eq]; exact ⟨w,l⟩

theorem expand {x y : α} (ab : Sub A B)
    (old : conn M D A) (w : embedded M D A S x y)
    (same : agrees M A D (join K (cut (fun z => B z ∧ ¬ A z) S)))
    (links : ∀ b, B b → ¬ A b → ∃ a, A a ∧ pair M K B a b)
    (nx : ¬ S x) (ne : x ≠ y) :
    conn M K B ∧ embedded M K B S x y := by
  let R := cut (fun z => B z ∧ ¬ A z) S
  have rb : Sub R B := fun _ h => h.1.1
  have ra : ∀ z, A z → ¬ R z := fun _ a h => h.1.2 a
  have e (T : Mask α) : join (join K R) T = join K (join R T) := by
    funext z; simp [join,or_assoc]
  constructor
  · intro C h
    have inner : ∀ u v, A u → A v → (C u ↔ C v) := by
      apply (transfer same).mp old C
      rintro u v ⟨a,b,n,T,s,f,g,p,q⟩
      change wins M u (join (join K R) T) at p
      change ¬ wins M u (add v (join (join K R) T)) at q
      rw [e] at p q
      exact h u v ⟨ab u a,ab v b,n,join R T,fun z t =>
        t.elim (rb z) (fun l => ab z (s z l)),fun t => t.elim (ra u a) f,
        fun t => t.elim (ra v b) g,p,q⟩
    have all (u : α) (b : B u) : C u ↔ C x := by
      by_cases a : A u
      · exact inner u x a w.1
      obtain ⟨z,az,p⟩ := links u b a
      exact (h z u p).symm.trans (inner z x az w.1)
    exact fun u v a b => (all u a).trans (all v b).symm
  · have eq : join R (cut A S) = cut B S := by
      funext z; unfold R cut join; specialize ab z; grind
    obtain ⟨a,b,p,q⟩ := w
    have u := (same x a (cut A S) (fun _ h => h.1) (fun h => nx h.2)).mp p
    have v := same x a (add y (cut A S))
      (fun _ h => h.elim (fun z => z.symm ▸ b) (fun z => z.1))
      (fun h => h.elim ne (fun z => nx z.2))
    have t (L : Mask α) : join L (add y (cut A S)) = add y (join L (cut A S)) := by
      funext z; simp [add,join,or_left_comm]
    rw [t,t] at v
    have l := mt v.mpr q
    change wins M x (join (join K R) (cut A S)) at u
    change ¬ wins M x (add y (join (join K R) (cut A S))) at l
    rw [e,eq] at u l
    exact ⟨ab x a,ab y b,u,l⟩

end LinearMatroid.AntichainLift
