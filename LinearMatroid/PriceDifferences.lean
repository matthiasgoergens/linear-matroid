import LinearMatroid.ContactForest
import LinearMatroid.GapCode

/-! A public traversal reads one root value and successive differences.
The orientation of a parent edge tells the decoder whether to subtract. -/
namespace LinearMatroid.PriceDifferences
open GapCode
variable {α : Type}
abbrev Step (α : Type) := α × Option (α × Bool)

inductive Ready : List (Step α) → Prop
  | nil : Ready []
  | root {x xs} : Ready xs → Ready ((x,none)::xs)
  | edge {x y b xs} : y ∈ xs.map Prod.fst → Ready xs → Ready ((x,some (y,b))::xs)

def Valid (p : α → Nat) (s : Step α) : Prop :=
  match s with
  | (_,none) => True
  | (x,some (y,true)) => p y ≤ p x
  | (x,some (y,false)) => p x ≤ p y

def delta (p : α → Nat) : Step α → Nat
  | (x,none) => p x
  | (x,some (y,true)) => p x - p y
  | (x,some (y,false)) => p y - p x

def code (z : Nat) := unary z.log2 ++ bits (z.log2+1) z

theorem size (z : Nat) : (code z).length = 2*z.log2 + 2 := by
  have aux (k : Nat) : (unary k).length = k+1 := by
    induction k <;> simp [unary, *]
  rw [code,List.length_append,aux,bits_len]
  omega

theorem one (x y : Nat) (u v : Bits) (h : code x ++ u = code y ++ v) :
    x = y ∧ u = v := by
  have fit (a : Nat) : a < 2^(a.log2+1) := by
    by_cases e : a = 0
    · subst a; exact Nat.two_pow_pos _
    exact (Nat.log2_lt e).mp (by omega)
  simp only [code,List.append_assoc] at h
  obtain ⟨e,r⟩ := unary_read _ _ _ _ h
  rw [e] at r
  exact bits_read _ _ _ _ _ (by rw [← e]; exact fit x) (fit y) r

def send (p : α → Nat) : List (Step α) → Bits
  | [] => []
  | s::xs => code (delta p s) ++ send p xs

theorem read {xs : List (Step α)} (ready : Ready xs) (p q : α → Nat)
    (a : ∀ s ∈ xs, Valid p s) (b : ∀ s ∈ xs, Valid q s)
    (u v : Bits) (h : send p xs ++ u = send q xs ++ v) :
    (∀ x ∈ xs.map Prod.fst, p x = q x) ∧ u = v := by
  induction ready with
  | nil => simp_all [send]
  | @root x xs _ ih =>
    simp only [send,List.append_assoc] at h
    obtain ⟨e,r⟩ := one _ _ _ _ h
    have rest := ih (fun s m => a s (by simp [m])) (fun s m => b s (by simp [m])) r
    simp only [delta] at e
    simp only [List.map_cons,List.mem_cons]
    grind
  | @edge x y t xs prev _ ih =>
    simp only [send,List.append_assoc] at h
    obtain ⟨e,r⟩ := one _ _ _ _ h
    have rest := ih (fun s m => a s (by simp [m])) (fun s m => b s (by simp [m])) r
    have py := rest.1 y prev
    have ap := a _ List.mem_cons_self
    have bq := b _ List.mem_cons_self
    have px : p x = q x := by cases t <;> simp [Valid,delta] at ap bq e <;> omega
    simp only [List.map_cons,List.mem_cons]
    grind

end LinearMatroid.PriceDifferences
