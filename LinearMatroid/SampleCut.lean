import LinearMatroid.LocalOrder

/-! Use the same sampled restriction in the primal and the dual. Each
label's ambiguity is independent of its own coin. On sampled labels the
ambiguous set is exactly the gap between the two cut endpoints. -/
namespace LinearMatroid.SampleCut
open Classical LocalOrder
noncomputable section
variable {α : Type}

def weak (M : Rank α) (S : Mask α) (x : α) (t : List α) :=
  M.r (seen S t) < M.r (add x (seen S t))

def strong (M : Rank α) (S : Mask α) (x : α) (t : List α) :=
  let a : Mask α := fun y => (y ≠ x ∧ ¬ S y) ∨ y ∈ t
  M.r a < M.r (add x a)

def live (M : Rank α) (S : Mask α) (x : α) (t : List α) :=
  weak M S x t ∧ ¬strong M S x t

theorem safe (M : Rank α) (S : Mask α) (x : α) (t : List α) :
    (strong M S x t → takeItem M allItems x t) ∧
    (takeItem M allItems x t → weak M S x t) := by
  exact ⟨fun h => ⟨trivial,Rank.smaller (fun _ a => .inr a.1) h⟩,
    fun h => Rank.smaller (fun _ a => ⟨a.1,trivial⟩) h.2⟩

theorem sampled (M : Rank α) (S : Mask α) (x : α) (t : List α) :
    (S x ∧ live M S x t) ↔ (upper M S x t ∧ ¬lower M S x t) := by
  by_cases hx : S x
  · have e : (fun y => (y ≠ x ∧ ¬S y) ∨ y ∈ t) = pool (fun y => ¬ S y) S t := by
      funext y
      by_cases h : y = x
      · subst y; simp [pool,seen,hx]
      by_cases hy : S y <;> simp [pool,seen,h,hy]
    simp only [upper,lower,takeItem,pick,live,weak,strong,e,hx,true_and]
  simp [hx,upper,takeItem]

def flip (x : α) (S : Mask α) : Mask α := fun y => if y = x then ¬ S y else S y

theorem own_coin (M : Rank α) (S : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
    live M (flip x S) x t = live M S x t := by
  have a : seen (flip x S) t = seen S t := by
    funext y; by_cases h : y = x <;> simp [seen,flip,h,fresh]
  have b : (fun y => (y ≠ x ∧ ¬flip x S y) ∨ y ∈ t) =
      (fun y => (y ≠ x ∧ ¬S y) ∨ y ∈ t) := by
    funext y; by_cases h : y = x <;> simp [flip,h]
  simp only [live,weak,strong,a,b]

/-- Unnormalised sum over the 2^n subsets. -/
def mass : List α → (Mask α → Nat) → Nat
  | [], f => f (fun _ => False)
  | x::xs, f => mass xs f + mass xs (fun S => f (flip x S))

theorem linear (xs : List α) (f g : Mask α → Nat) :
    mass xs (fun S => f S + g S) = mass xs f + mass xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass]
    rw [ih,ih (fun S => f (flip x S)) (fun S => g (flip x S))]
    omega

theorem symmetry (xs : List α) (x : α) (hx : x ∈ xs) (f : Mask α → Nat) :
    mass xs (fun S => f (flip x S)) = mass xs f := by
  induction xs generalizing f with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [mass]
    rcases List.mem_cons.mp hx with rfl|h
    · have twice (S : Mask α) : flip x (flip x S) = S := by
        funext a; by_cases e : a = x <;> simp [flip,e]
      simp only [twice,Nat.add_comm]
    · have comm (S : Mask α) : flip x (flip y S) = flip y (flip x S) := by
        funext a
        by_cases u : a = x <;> by_cases v : a = y <;> simp [flip,u,v] <;> grind
      simp only [comm]
      rw [ih h,ih h (fun S => f (flip y S))]

theorem twice (xs : List α) (full : ∀ x, x ∈ xs)
    (f : Mask α → α → List α → Prop)
    (fair : ∀ S x t, x ∉ t → f (flip x S) x t = f S x t)
    (ys : List α) (nd : ys.Nodup) :
    mass xs (fun S => tally (f S) ys) =
      2 * mass xs (fun S => tally (fun x t => S x ∧ f S x t) ys) := by
  induction ys with
  | nil => have z : mass xs (fun _ => 0) = 0 := by clear full; induction xs <;> simp_all [mass]
           simp [tally,z]
  | cons x t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    let g := fun S : Mask α => if S x ∧ f S x t then 1 else 0
    have e : (fun S => if f S x t then 1 else 0) =
        (fun S => g S + g (flip x S)) := by
      funext S
      simp only [g,fair S x t a]
      by_cases h : S x <;> simp [flip,h]
    simp only [tally,linear]
    rw [e,linear,symmetry xs x (full x) g,ih b]
    rw [Nat.mul_add, Nat.two_mul, Nat.two_mul]
    congr 3 <;> funext S <;> unfold g <;> split <;> simp_all


def connectivity (M : Rank α) (S : Mask α) :=
  M.r S + M.r (fun x => ¬ S x) - M.r allItems

theorem cut_identity (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    mass xs (fun S => tally (live M S) xs) = 2 * mass xs (connectivity M) := by
  rw [twice xs full _ (own_coin M) xs nd]
  have h : (fun S => tally (fun x t => S x ∧ live M S x t) xs) = connectivity M := by
    funext S
    have e : (fun x t => S x ∧ live M S x t) =
        (fun x t => upper M S x t ∧ ¬lower M S x t) := by
      funext x t; exact propext (sampled M S x t)
    rw [e,connectivity]
    have r := width M S xs full
    dsimp only at r
    omega
  rw [h]

theorem keep_identity (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    mass xs (fun S => tally (weak M S) xs) = 2 * mass xs M.r := by
  have fair (S : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
      weak M (flip x S) x t = weak M S x t := by
    have a : seen (flip x S) t = seen S t := by
      funext y; by_cases h : y = x <;> simp [seen,flip,h,fresh]
    simp only [weak,a]
  rw [twice xs full _ fair xs nd]
  have h : (fun S => tally (fun x t => S x ∧ weak M S x t) xs) = M.r := by
    funext S
    change tally (takeItem M S) xs = M.r S
    rw [greedy_rank,show seen S xs = S by funext x; simp [seen,full]]
  rw [h]

end
end LinearMatroid.SampleCut
