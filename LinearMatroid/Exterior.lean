import LinearMatroid.RankSplit

/-! Comparing two scans over different prefixes. The rank budget
uses only their common part and their union. -/
namespace LinearMatroid.Exterior
open Classical LocalOrder
noncomputable section
variable {α : Type}

def dist (f g : α → List α → Prop) :=
  tally (fun x t => ¬ (f x t ↔ g x t))

theorem triangle (f g h : α → List α → Prop) (u : List α) :
    dist f h u ≤ dist f g u + dist g h u := by
  induction u with
  | nil => simp [dist,tally]
  | cons x t ih =>
    simp only [dist,tally] at *
    grind

def wins (M : Rank α) (p : Mask α) := pick M p allItems

theorem width (M : Rank α) {l p q h : Mask α}
    (lp : Sub l p) (lq : Sub l q) (ph : Sub p h) (qh : Sub q h)
    (u : List α) :
    dist (wins M p) (wins M q) u + tally (wins M h) u ≤ tally (wins M l) u := by
  induction u with
  | nil => simp [dist,tally]
  | cons x t ih =>
    have inc {a b : Mask α} (le : Sub a b) (yes : wins M b x t) :
        wins M a x t :=
      ⟨trivial, Rank.smaller (fun _ hx => hx.imp_left (le _)) yes.2⟩
    have := inc lp
    have := inc lq
    have := inc ph
    have := inc qh
    simp only [dist,tally] at *
    grind

structure Charge (M : Rank α) (p q : Mask α) (u : List α) (c : Nat) where
  lo : Mask α
  hi : Mask α
  lp : Sub lo p
  lq : Sub lo q
  ph : Sub p hi
  qh : Sub q hi
  bill : M.r (pool lo allItems u) + M.r hi ≤
    M.r (pool hi allItems u) + M.r lo + c

theorem bound {M : Rank α} {p q : Mask α} {u : List α} {c : Nat}
    (pay : Charge M p q u c) : dist (wins M p) (wins M q) u ≤ c := by
  have w := width M pay.lp pay.lq pay.ph pay.qh u
  unfold wins at w ⊢
  have := pay.bill
  have := total M pay.lo allItems u
  have := total M pay.hi allItems u
  omega

theorem transfer {A B : Rank α} {a b e : Mask α} {u : List α} {c d : Nat}
    (left : Charge A a e u c) (right : Charge B e b u d) :
    dist (wins A a) (wins B b) u ≤ dist (wins A e) (wins B e) u + c + d := by
  have := bound left
  have := bound right
  have := triangle (wins A a) (wins A e) (wins B b) u
  have := triangle (wins A e) (wins B e) (wins B b) u
  omega
end
end LinearMatroid.Exterior
