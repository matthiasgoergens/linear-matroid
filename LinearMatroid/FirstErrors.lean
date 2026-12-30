import LinearMatroid.Cover

/-! The error stream is in reverse priority order. Each entry tests
two labels. Only the joint sampling of these labels retains it. -/
namespace LinearMatroid.FirstErrors
open Classical
noncomputable section
variable {α : Type}

abbrev Edge (α : Type) := α × α
abbrev Sample (α : Type) := α → Bool

def hit (s : Sample α) (e : Edge α) := s e.1 = true ∧ s e.2 = true

def affected (e f : Edge α) :=
  f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2

def alter (e : Edge α) (a b : Bool) (s : Sample α) (x : α) :=
  if x = e.1 then s x ^^ a else if x = e.2 then s x ^^ b else s x

theorem undo (e : Edge α) (a b : Bool) (s : Sample α) :
    alter e a b (alter e a b s) = s := by
  funext x
  unfold alter
  have same (y z : Bool) : ((y ^^ z) ^^ z) = y := by cases y <;> cases z <;> rfl
  split
  · exact same _ _
  · split
    · exact same _ _
    · rfl

theorem count (e : Edge α) (a b : Bool) (s : Sample α) (xs : List (Edge α)) :
    sizeOfMask (hit (alter e a b s)) xs ≤
      sizeOfMask (hit s) xs + sizeOfMask (affected e) xs := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons f xs ih =>
    have h : hit (alter e a b s) f → hit s f ∨ affected e f := by
      unfold hit alter affected
      grind
    simp only [sizeOfMask,tally] at *
    grind

def early (s : Sample α) (k : Nat) (_ : Edge α) (t : List (Edge α)) :=
  sizeOfMask (hit s) t < k

def charged (s : Sample α) (k : Nat) (e : Edge α) (t : List (Edge α)) :=
  hit s e ∧ early s k e t

theorem force (s : Sample α) (k d : Nat) (e : Edge α) (t : List (Edge α))
    (h : early s k e t) (small : sizeOfMask (affected e) t ≤ d) :
    ∃ a b, charged (alter e a b s) (k+d) e t := by
  refine ⟨!(s e.1), !(s e.2), ?_, ?_⟩
  · unfold hit alter
    by_cases eq : e.2 = e.1 <;> simp [eq]
  · have := count e (!(s e.1)) (!(s e.2)) s t
    unfold early at *
    omega

theorem limit (s : Sample α) (k : Nat) (xs : List (Edge α)) :
    tally (charged s k) xs = min k (sizeOfMask (hit s) xs) := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons e xs ih =>
    simp only [tally,ih,charged,early]
    unfold sizeOfMask
    rw [tally]
    by_cases u : hit s e <;> simp [u] <;> grind

end
end LinearMatroid.FirstErrors

namespace LinearMatroid.FirstErrors
open Classical
noncomputable section
variable {α : Type}

def total (ss : List (Sample α)) (f : Sample α → Nat) := (ss.map f).sum

theorem sumBound (ss : List (Sample α)) (f : Sample α → Nat)
    (k : Nat) (h : ∀ s, f s ≤ k) : total ss f ≤ ss.length * k := by
  unfold total
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h s
    omega

theorem separate (ss : List (Sample α)) (f g : Sample α → Nat) :
    total ss (fun s => f s + g s) = total ss f + total ss g := by
  unfold total
  induction ss with
  | nil => simp
  | cons s ss ih => simp only [List.map_cons,List.sum_cons]; omega

theorem push (ss : List (Sample α)) (e : Edge α) (t : List (Edge α))
    (k d : Nat) (small : sizeOfMask (affected e) t ≤ d)
    (symm : ∀ a b, (ss.map (alter e a b)).Perm ss) :
    total ss (fun s => if early s k e t then 1 else 0) ≤
      4 * total ss (fun s => if charged s (k+d) e t then 1 else 0) := by
  let f := fun s => if charged s (k+d) e t then 1 else 0
  have same (a b) : total ss (fun s => f (alter e a b s)) = total ss f := by
    have u := (symm a b).map f
    rw [List.map_map] at u
    have perm {x y : List Nat} (h : x.Perm y) : x.sum = y.sum := by
      induction h with
      | nil => rfl
      | cons x _ ih => simp [ih]
      | swap => simp only [List.sum_cons]; omega
      | trans _ _ i j => exact i.trans j
    exact perm u
  have bound (xs : List (Sample α)) :
      total xs (fun s => if early s k e t then 1 else 0) ≤
      total xs (fun s => f (alter e false false s)) +
      total xs (fun s => f (alter e false true s)) +
      total xs (fun s => f (alter e true false s)) +
      total xs (fun s => f (alter e true true s)) := by
    unfold total
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons]
      split
      · rename_i h
        obtain ⟨a,b,m⟩ := force s k d e t h small
        have : f (alter e a b s) = 1 := by simp [f,m]
        cases a <;> cases b <;> omega
      · omega
  specialize bound ss
  rw [same,same,same,same] at bound
  exact Nat.le_trans bound (by change _ ≤ 4 * total ss f; omega)

theorem prefixBound (ss : List (Sample α)) (xs : List (Edge α)) (k d : Nat)
    (small : ∀ e t, (∃ p, xs = p ++ e::t) → sizeOfMask (affected e) t ≤ d)
    (symm : ∀ e a b, (ss.map (alter e a b)).Perm ss) :
    total ss (fun s => tally (early s k) xs) ≤ 4 * (ss.length * (k+d)) := by
  have b : total ss (fun s => tally (early s k) xs) ≤
      4 * total ss (fun s => tally (charged s (k+d)) xs) := by
    induction xs with
    | nil => simp [tally,total]; omega
    | cons e xs ih =>
      specialize ih (fun a t h => by
        obtain ⟨p,hp⟩ := h
        exact small a t ⟨e::p, by simp [hp]⟩)
      have := push ss e xs k d (small e xs ⟨[],rfl⟩) (symm e)
      simp only [tally,separate]
      omega
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (sumBound _ _ _ (fun s => by
    rw [limit]; exact Nat.min_le_left _ _)))

end
end LinearMatroid.FirstErrors
