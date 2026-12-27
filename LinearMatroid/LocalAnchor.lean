import LinearMatroid.RowAnchor
import LinearMatroid.CellSpan

/-! A truncated local report certifies full cost below its cap.
The report can be used in arbitrary unions, even across overlapping
blocks with unrelated anchors and caps. -/
namespace LinearMatroid.LocalAnchor
open ActiveSpan
variable {α : Type}

def cap (f : Cost α) (t : Nat) : Cost α where
  r a := min t (f.r a)
  mono h := by have := f.mono h; omega
  dim a b c h := by
    have := f.dim a b c h
    have := f.mono h
    have := f.mono (a := a) (b := join a c) fun _ e => Or.inl e
    omega

/-- Sum all local queries before requesting a single span. -/
def batch (l : List (Cost α)) : Cost α where
  r a := (l.map fun f => f.r a).sum
  mono := by
    intro a b h
    induction l with
    | nil => exact Nat.le_refl _
    | cons f l ih => exact Nat.add_le_add (f.mono h) ih
  dim a b c h := by
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.map_cons,List.sum_cons]
      have := f.dim a b c h
      omega

theorem unbatch (l : List (Cost α)) (x y : S α) (sub : inc x y)
    (eq : (batch l).r x = (batch l).r y) :
    ∀ f ∈ l, f.r x = f.r y := by
  induction l with
  | nil => simp
  | cons f l ih =>
    change f.r x + (batch l).r x = f.r y + (batch l).r y at eq
    have := f.mono sub
    have := (batch l).mono sub
    intro g hg
    rcases List.mem_cons.mp hg with rfl | m
    · omega
    · exact ih (by omega) g m

/-- The cap is tested using only the reported cells. -/
theorem unlock (f : Cost α) (t : Nat) (a p : S α) (l : List (Pair α))
    (sub : inc p a) (pilot : (cap f t).r p = (cap f t).r a)
    (ok : ∀ i ∈ l, inc i.2 i.1 ∧ gain (cap f t) p i.1 = gain (cap f t) p i.2)
    (small : f.r (collect p l Prod.snd) < t) :
    f.r (collect p l Prod.snd) = f.r (collect a l Prod.fst) := by
  have eq := RowAnchor.anchored (cap f t) p l ok
  have ext (z w : S α) (h : inc z w) (e : (cap f t).r z = (cap f t).r w) :
      (cap f t).r (collect z l Prod.fst) = (cap f t).r (collect w l Prod.fst) := by
    clear ok eq small
    induction l generalizing z w with
    | nil => exact e
    | cons i l ih =>
      exact ih (join z i.1) (join w i.1) (fun j u => Or.imp_left (h j) u)
        (CellSpan.extend _ _ _ _ h e)
  have he := eq.symm.trans (ext p a sub pilot)
  simp only [cap] at he
  omega

/-- Local decisions can be combined in any global context. -/
theorem combine (f : Cost α) (z : S α) (l : List (Pair α))
    (ok : ∀ i ∈ l, inc i.2 i.1 ∧ f.r i.1 = f.r i.2) :
    f.r (collect z l Prod.fst) = f.r (collect z l Prod.snd) := by
  apply RowAnchor.anchored
  intro i e
  obtain ⟨s,h⟩ := ok i e
  have eq := CellSpan.extend f i.2 i.1 z s h.symm
  have comm (x : S α) : join x z = join z x := by
    funext j; exact propext or_comm
  rw [comm,comm i.1] at eq
  exact ⟨s,by unfold gain; rw [eq]⟩
end LinearMatroid.LocalAnchor
