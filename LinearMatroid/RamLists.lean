import LinearMatroid.RamOrder
import LinearMatroid.TwoWalkWork

/-! A linked-list index replaces the hash table. No assumptions on collisions.
Each scan frame charges tag and field reads, a comparison and branch, stack
save/restore, return, and (where applicable) a cons allocation and writes.
A map/filter callback carries its own additional bill. -/
namespace LinearMatroid.Ram
open Offline Two Two.Direct

def member (x : Nat) : IDs → Run Bool
  | [] => ⟨false,8⟩
  | y::ys =>
    if x = y then ⟨true,16⟩ else
      let t := member x ys
      ⟨t.val,t.steps+24⟩

@[simp] theorem member_val (x : Nat) (xs : IDs) :
    (member x xs).val = decide (x ∈ xs) := by
  induction xs with
  | nil => simp [member]
  | cons y ys ih =>
    by_cases h : x = y <;> simp [member,h,ih]

theorem member_steps (x : Nat) (xs : IDs) :
    (member x xs).steps ≤ 24*(xs.length+1) := by
  induction xs with
  | nil => simp [member]
  | cons y ys ih => rw [member,List.length_cons]; split <;> simp only <;> omega

/-- Return the first index or length plus label if absent. -/
def locate (x : Nat) : IDs → Run Nat
  | [] => ⟨x,8⟩
  | y::ys =>
    if x = y then ⟨0,16⟩ else
      let t := locate x ys
      ⟨t.val+1,t.steps+32⟩

def keys (xs : IDs) : Weight := fun x => (locate x xs).val

theorem keys_eq (xs : IDs) : keys xs = positions xs := by
  funext x
  unfold keys positions
  induction xs with
  | nil => simp [locate]
  | cons y ys ih =>
    by_cases e : x = y
    · simp [locate,e]
    · by_cases h : x ∈ ys <;>
        simp [locate,e,h,List.idxOf_cons,Ne.symm e] at ih ⊢ <;> omega

theorem locate_steps (x : Nat) (xs : IDs) :
    (locate x xs).steps ≤ 32*(xs.length+1) := by
  induction xs with
  | nil => simp [locate]
  | cons y ys ih => rw [locate,List.length_cons]; split <;> simp only <;> omega

/-- A cached operation reserves one million units per position lookup.
Scale the entire charge if the table would exceed that allowance.
The multiplier is ghost state. All reachable tables fit without scaling. -/
def cacheFactor (xs : IDs) :=
  if 32*(xs.length+1) ≤ 1000000 then 1 else 32*(xs.length+1)

theorem key_steps (x : Nat) (xs : IDs) :
    (locate x xs).steps ≤ cacheFactor xs * 1000000 := by
  have := locate_steps x xs
  unfold cacheFactor
  split <;> omega

theorem sort_factor (le : Comparison.Oracle) {xs : IDs} (h : xs.length ≤ 8192) :
    cacheFactor (sort le xs).val.val = 1 := by
  rw [sort_val,cacheFactor,order_length]
  exact ite_eq_left (by omega)

def select (f : Nat → Run Bool) : IDs → Run IDs
  | [] => ⟨[],8⟩
  | x::xs =>
    let p := f x
    let t := select f xs
    ⟨if p.val then x::t.val else t.val,p.steps+t.steps+40⟩

theorem select_val (f : Nat → Run Bool) (xs : IDs) :
    (select f xs).val = xs.filter (fun x => (f x).val) := by
  induction xs <;> simp_all [select,List.filter_cons]

theorem select_steps (f : Nat → Run Bool) (xs : IDs) (p : Nat)
    (h : ∀ x, (f x).steps ≤ p) :
    (select f xs).steps ≤ xs.length*(p+40)+8 := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have := h x
    simp only [select,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def collect (f : Nat → Run α) : IDs → Run (List (Nat × α))
  | [] => ⟨[],8⟩
  | x::xs =>
    let p := f x
    let t := collect f xs
    ⟨(x,p.val)::t.val,p.steps+t.steps+48⟩

theorem collect_val (f : Nat → Run α) (xs : IDs) :
    (collect f xs).val = xs.map (fun x => (x,(f x).val)) := by
  induction xs <;> simp_all [collect]

theorem collect_steps (f : Nat → Run α) (xs : IDs) (p : Nat)
    (h : ∀ x, (f x).steps ≤ p) :
    (collect f xs).steps ≤ xs.length*(p+48)+8 := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have := h x
    simp only [collect,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Concatenate live lists. Charge even steps contributing no labels. -/
def flatten : Path → Run IDs
  | [] => ⟨[],8⟩
  | (xs,_,_)::u =>
    let t := flatten u
    let p := append xs t.val
    ⟨p.val,t.steps+p.steps+32⟩

theorem flatten_val (v : Path) : (flatten v).val = PathProof.labels v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rcases b with ⟨xs,k,j⟩
    simp [flatten,ih,PathProof.labels]

theorem flatten_steps (v : Path) :
    (flatten v).steps ≤ 64*(v.length+(PathProof.labels v).length+1) := by
  induction v with
  | nil => simp [flatten,PathProof.labels]
  | cons b v ih =>
    rcases b with ⟨xs,k,j⟩
    have := append_steps xs (flatten v).val
    simp only [flatten,PathProof.labels,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

def snoc (b : IDs × Nat × Nat) : Path → Run Path
  | [] => ⟨[b],16⟩
  | x::xs =>
    let t := snoc b xs
    ⟨x::t.val,t.steps+32⟩

theorem snoc_val (b : IDs × Nat × Nat) (v : Path) : (snoc b v).val = v ++ [b] := by
  induction v <;> simp_all [snoc]

theorem snoc_steps (b : IDs × Nat × Nat) (v : Path) :
    (snoc b v).steps ≤ 32*(v.length+1) := by
  induction v <;> simp [snoc] <;> omega

end LinearMatroid.Ram
