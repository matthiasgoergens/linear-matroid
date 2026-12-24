import LinearMatroid.Frontier

/-! A minimal ideal with an additional rejection. Weight w counts
labels not yet known to lose, including all undetermined labels. -/
namespace LinearMatroid.CliquePeel
open Classical
open SwapComponents
variable {α : Type} {M : Rank α} {p : α → α → Prop}

def top (p : α → α → Prop) (A : Mask α) (x : α) :=
  A x ∧ ∀ y, A y → p x y → False

theorem remove {A : Mask α} {x : α} (i : ideal p A) (h : top p A x) :
    ideal p (erase A x) := by
  intro a b e hb
  exact ⟨i a b e hb.1, fun eq => h.2 b hb.1 (eq ▸ e)⟩

theorem restore {A : Mask α} {x : α} (h : A x) :
    add x (erase A x) = A := by
  funext y
  simp only [add,erase]
  grind

/-- Every proper subideal attains its unmarked count. -/
structure First (M : Rank α) (p : α → α → Prop) (A K : Mask α)
    (w : Mask α → Nat) : Prop where
  down : ideal p A
  short : M.r A < w A
  exactBelow : ∀ B, ideal p B → Sub B A → (∃ x, A x ∧ ¬ B x) → M.r B = w B
  count : ∀ B x, B x → w B = w (erase B x) + (if K x then 0 else 1)

variable {A K : Mask α} {w : Mask α → Nat}

theorem single (f : First M p A K w) {x : α} (h : top p A x) :
    ¬ K x ∧ M.r (erase A x) = M.r A ∧ w A = M.r A + 1 := by
  have e := f.exactBelow _ (remove f.down h) (fun _ u => u.1)
    ⟨x,h.1,fun u => u.2 rfl⟩
  have b := (M.step x (erase A x)).1
  rw [restore h.1] at b
  have c := f.count A x h.1
  have d := f.short
  split at c <;> simp_all <;> omega

theorem clique (f : First M p A K w) {x y : α} (hx : top p A x)
    (hy : top p A y) (ne : x ≠ y) : edge M p x y := by
  let B := erase (erase A x) y
  have hy' : top p (erase A x) y :=
    ⟨⟨hy.1,Ne.symm ne⟩,fun z u => hy.2 z u.1⟩
  have i : ideal p B := remove (remove f.down hx) hy'
  have ax : avail p B x := by
    exact ⟨fun u => u.1.2 rfl,fun z h =>
      ⟨⟨f.down z x h hx.1,fun e => hx.2 x hx.1 (e ▸ h)⟩,fun e => hy.2 x hx.1 (e ▸ h)⟩⟩
  have ay : avail p B y := by
    exact ⟨fun u => u.2 rfl,fun z h =>
      ⟨⟨f.down z y h hy.1,fun e => hx.2 y hy.1 (e ▸ h)⟩,fun e => hy.2 y hy.1 (e ▸ h)⟩⟩
  refine ⟨ne,B,i,ax,ay,?_⟩
  have wB := f.exactBelow B i (fun _ u => u.1.1) ⟨y,hy.1,ay.1⟩
  obtain ⟨_,sx,sz⟩ := single f hx
  obtain ⟨ny,sy,_⟩ := single f hy
  have dy := f.count (erase A x) y hy'.1
  simp only [ny,ite_false] at dy
  have wx := f.exactBelow _ (remove f.down hx) (fun _ u => u.1)
    ⟨x,hx.1,fun u => u.2 rfl⟩
  have ex : add x B = erase A y := by
    funext z
    simp only [B,add,erase]
    have := hx.1
    grind
  have ey : add y B = erase A x := restore hy'.1
  rw [ex,ey,restore hx.1,sx,sy]
  unfold B at wB ⊢
  omega

theorem rejected (f : First M p A K w) {x : α} (hx : top p A x)
    (before : Mask α) (h : Sub (erase A x) before) :
    M.r (add x before) = M.r before := by
  have d := M.diminish x _ _ h
  rw [restore hx.1] at d
  have := (single f hx).2.1
  have := (M.step x before).1
  omega

end LinearMatroid.CliquePeel
