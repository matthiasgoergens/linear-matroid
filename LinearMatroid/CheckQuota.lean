import LinearMatroid.ComparisonQuota

/-! A finite optimality check for use during synthesis. Neither the
competitor masks nor the upper sets need to be supplied by the caller. -/
namespace LinearMatroid.CheckQuota
open Offline Decision Comparison

def masks : IDs → List Test
  | [] => [fun _ => false]
  | x::xs => (masks xs).flatMap fun b =>
      [fun y => if y = x then false else b y,
       fun y => if y = x then true else b y]

theorem covers (xs : IDs) (a : Test) : ∃ b ∈ masks xs, ∀ x ∈ xs, b x = a x := by
  induction xs with
  | nil => exact ⟨fun _ => false,by simp [masks],by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨fun y => if y = x then a x else b y,
      List.mem_flatMap.mpr ⟨b,hb,?_⟩,?_⟩
    · cases a x <;> simp
    intro y hy
    dsimp only
    split
    · subst y; rfl
    next h => exact e y ((List.mem_cons.mp hy).resolve_left h)

private def allowed (rs : List Family.Rule) (ys : IDs) :=
  rs.all fun r => decide (ys.countP r.mem ≤ r.cap)

private def upward (xs : IDs) (le : Oracle) (u : Test) :=
  xs.all fun x => xs.all fun y =>
    decide (u x = true → le x y = true → u y = true)

private def dominates (xs : IDs) (le : Oracle) (a b : IDs) :=
  (masks xs).all fun u =>
    decide (upward xs le u = true → b.countP u ≤ a.countP u)

def check (xs : IDs) (rs : List Family.Rule) (le : Oracle) (a : Test) : Bool :=
  let chosen := xs.filter a
  allowed rs chosen && (masks xs).all fun b =>
    let other := xs.filter b
    if allowed rs other then
      decide (other.length ≤ chosen.length) && dominates xs le chosen other
    else true

private theorem allowed_iff (rs : List Family.Rule) (ys : IDs) :
    allowed rs ys = true ↔ Family.Allows rs ys := by
  simp [allowed,Family.Allows]

private theorem upward_iff (xs : IDs) (le : Oracle) (u : Test) :
    upward xs le u = true ↔ Upper xs le u := by
  simp only [upward,Upper,List.all_eq_true,decide_eq_true_eq]

private theorem dominates_iff (xs : IDs) (le : Oracle) {a b : IDs}
    (ha : a ⊆ xs) (hb : b ⊆ xs) :
    dominates xs le a b = true ↔ Dominates xs le a b := by
  simp only [dominates,List.all_eq_true,decide_eq_true_eq,upward_iff]
  constructor
  · intro h u up
    obtain ⟨v,hv,eq⟩ := covers xs u
    have vup : Upper xs le v := by
      intro x hx y hy
      rw [eq x hx,eq y hy]
      exact up x hx y hy
    have eq' (ys : IDs) (sub : ys ⊆ xs) : ys.countP v = ys.countP u :=
      List.countP_congr (fun x hx => by rw [eq x (sub hx)])
    rw [←eq' a ha,←eq' b hb]
    exact h v hv vup
  · exact fun h u _ => h u

theorem check_iff (xs : IDs) (rs : List Family.Rule) (le : Oracle) (a : Test) :
    check xs rs le a = true ↔ Optimal xs (Family.Allows rs) le a := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Optimal,allowed_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h b hb
    obtain ⟨c,hc,eq⟩ := covers xs b
    have e : xs.filter c = xs.filter b := List.filter_congr eq
    have z := h c hc
    rw [e] at z
    simpa [allowed_iff,hb,dominates_iff xs le List.filter_sublist.subset
      List.filter_sublist.subset] using z
  · intro h b _
    split
    next ab =>
      obtain ⟨len,dom⟩ := h b ((allowed_iff _ _).mp ab)
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true len,(dominates_iff _ _
        List.filter_sublist.subset List.filter_sublist.subset).mpr dom⟩
    · rfl

end LinearMatroid.CheckQuota
