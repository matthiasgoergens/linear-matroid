import LinearMatroid.PivotalTree
import LinearMatroid.GapCode

/-! Decoding a split from previously announced separating levels, and
the savings from an acyclic choice of offers. -/
namespace LinearMatroid.PartnerCode
open GapCode
variable {α : Type}

/-- The second coordinate is a guide already decoded, or none at a root.
The list is in reverse traversal order. -/
abbrev Guide (α : Type) := List (α × Option α)

inductive Ready : Guide α → Prop
| nil : Ready []
| root {x xs} : Ready xs → Ready ((x,none)::xs)
| link {x y xs} : y ∈ xs.map Prod.fst → Ready xs → Ready ((x,some y)::xs)

def send (b : α → Bool) : Guide α → Bits
| [] => []
| (x,none)::xs => b x :: send b xs
| (_,some _)::xs => send b xs

def links : Guide α → Nat
| [] => 0
| (_,none)::xs => links xs
| (_,some _)::xs => links xs + 1

theorem size (b : α → Bool) (xs : Guide α) :
    (send b xs).length + links xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨x,_|y⟩ <;> simp [send,links] <;> omega

/-- The equality tests on the links are known because each edge
has a named first separating depth. Only roots consume bits. -/
theorem read {xs : Guide α} (ok : Ready xs) (a b : α → Bool)
    (s t : Bits)
    (link : ∀ x y, (x,some y) ∈ xs → (a x = a y ↔ b x = b y))
    (same : send a xs ++ s = send b xs ++ t) :
    (∀ x ∈ xs.map Prod.fst, a x = b x) ∧ s = t := by
  induction ok with
  | nil => simp [send] at *; assumption
  | @root x xs _ ih =>
    simp only [send,List.cons_append,List.cons.injEq] at same
    obtain ⟨tail,e⟩ := ih (fun i j h => link i j (by simp [h])) same.2
    exact ⟨by simp only [List.map_cons,List.mem_cons]; grind, e⟩
  | @link x y xs hy _ ih =>
    obtain ⟨tail,e⟩ := ih (fun i j h => link i j (by simp [h])) same
    have h := link x y (by simp)
    have eq := tail y hy
    have head : a x = b x := by cases ax : a x <;> cases bx : b x <;>
      cases ay : (a y) <;> grind
    exact ⟨by simp only [List.map_cons,List.mem_cons]; grind, e⟩

/-- The final zero announces the separation level counted from below. -/
theorem unary_size (x : Nat) : (unary x).length = x+1 := by
  induction x <;> simp [unary, *]

structure Offer where
  birth : Nat
  split : Nat
  scale : Nat

def life (e : Offer) := e.split + 1 - e.birth
def saving (e : Offer) := life e - e.scale

/-- Pay the identifying price and unary separation word for each
selected edge. The rest of its possible H bits are covered by
its lifetime. -/
theorem ledger (H n roots : Nat) (es : List Offer) (forest : es.length ≤ n)
    (valid : ∀ e ∈ es, e.birth ≤ e.split ∧ e.split < H ∧ e.scale ≤ life e)
    (bill : roots + (es.map life).sum = n*H) :
    roots + (es.map (fun e => e.scale + (unary (H-1-e.split)).length)).sum +
      2*(es.map saving).sum ≤ 2*(n*H) + n := by
  have cap := Nat.mul_le_mul_right H forest
  suffices (es.map (fun e => e.scale + (unary (H-1-e.split)).length)).sum +
      2*(es.map saving).sum ≤ es.length*H + (es.map life).sum + es.length by omega
  clear forest bill cap
  induction es with
  | nil => simp
  | cons e es ih =>
    have h := valid e (by simp)
    specialize ih (fun x hx => valid x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,unary_size] at ih ⊢
    unfold saving life at *
    omega

/-- Exact price of all accepted decisions and their separation
announcements, excluding the separately bounded declined mass. -/
theorem accepted (H n roots B : Nat) (es : List Offer) (forest : es.length ≤ n)
    (valid : ∀ e ∈ es, e.birth ≤ e.split ∧ e.split < H ∧ e.scale ≤ life e)
    (bill : roots + (es.map life).sum = n*H)
    (kruskal : B + (es.map saving).sum = n*H) :
    roots + (es.map (fun e => 1 + 5*e.scale + (unary (H-1-e.split)).length)).sum
      ≤ 2*n + 6*B := by
  have base := ledger H n roots es forest valid bill
  have ident : (es.map saving).sum + (es.map Offer.scale).sum = (es.map life).sum := by
    clear forest bill kruskal base
    induction es with
    | nil => simp
    | cons e es ih =>
      have := valid e (by simp)
      specialize ih (fun x hx => valid x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]
      unfold saving at *
      omega
  have cost : (es.map (fun e => 1 + 5*e.scale + (unary (H-1-e.split)).length)).sum =
      es.length + 4*(es.map Offer.scale).sum +
      (es.map (fun e => e.scale + (unary (H-1-e.split)).length)).sum := by
    clear forest bill kruskal base ident valid
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  omega

end LinearMatroid.PartnerCode
