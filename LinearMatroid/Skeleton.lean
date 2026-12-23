import LinearMatroid.BatchTree

/-! Count the batches in the explicit skeleton decomposition. A push is
a join with a singleton. A pop adds no side mass but can require an extra
short tail. Reserve one tail even for an empty run. -/
namespace LinearMatroid.Skeleton
open Forest

structure Counts where
  terminals : Nat
  forks : Nat
  chunks : Nat
  pending : Nat
  largest : Nat

def terminal (n : Nat) : Counts := ⟨1,0,0,0,n⟩

def branch (a b : Counts) : Counts :=
  ⟨a.terminals + b.terminals,a.forks + b.forks + 1,a.chunks + b.chunks,0,
    max (max a.largest b.largest) (max a.pending b.pending)⟩

def add (B : Nat) (a : Counts) (x : Nat) : Counts :=
  let m := a.pending + x
  if B ≤ m then {a with chunks := a.chunks + 1, pending := 0, largest := max a.largest m}
  else {a with pending := m}

/-- Used only on subtrees with strictly more than B occurrences. -/
def count (B : Nat) : Tree → Counts
  | .nil => terminal 0
  | .pop s => count B s
  | .push s _ => if B < nkeys s then add B (count B s) 1 else terminal (nkeys s + 1)
  | .join s t =>
    if B < nkeys s then
      if B < nkeys t then branch (count B s) (count B t)
      else add B (count B s) (nkeys t)
    else if B < nkeys t then add B (count B t) (nkeys s)
    else terminal (nkeys s + nkeys t)

structure Bounds (B n : Nat) (a : Counts) : Prop where
  mass : B*a.terminals ≤ n
  binary : a.forks + 1 = a.terminals
  closed : B*a.chunks + a.pending ≤ n
  short : a.pending < B
  localSize : a.largest ≤ 2*B

private theorem start {B n : Nat} (big : B < n) (pos : 0 < B) (h : n ≤ 2*B) :
    Bounds B n (terminal n) := by
  constructor <;> simp [terminal] <;> omega

private theorem side {B n : Nat} {a : Counts} (h : Bounds B n a) {x : Nat}
    (small : x ≤ B) : Bounds B (n+x) (add B a x) := by
  obtain ⟨m,f,c,p,l⟩ := h
  unfold add
  dsimp
  split <;> constructor <;> simp [Nat.mul_add] <;> omega

private theorem fork {B n k : Nat} {a b : Counts} (h : Bounds B n a) (g : Bounds B k b) :
    Bounds B (n+k) (branch a b) := by
  obtain ⟨m,f,c,p,l⟩ := h
  obtain ⟨u,v,w,y,z⟩ := g
  constructor <;> simp [branch,Nat.mul_add] <;> omega

theorem bounds {B : Nat} (pos : 0 < B) (s : Tree) (big : B < nkeys s) :
    Bounds B (nkeys s) (count B s) := by
  induction s with
  | nil => simp [nkeys,ids] at big
  | pop s ih => exact ih big
  | push s x ih =>
    change B < nkeys s + 1 at big
    change Bounds B (nkeys s + 1) _
    rw [count]
    split
    · exact side (ih (by assumption)) pos
    · exact start big pos (by omega)
  | join s t ih jh =>
    have e : nkeys (.join s t) = nkeys s + nkeys t := by simp [nkeys,ids]
    rw [e] at big ⊢
    rw [count]
    split
    · split
      · exact fork (ih (by assumption)) (jh (by assumption))
      · exact side (ih (by assumption)) (by omega)
    · split
      · rw [Nat.add_comm]
        exact side (jh (by assumption)) (by omega)
      · exact start big pos (by omega)

/-- Two batches per terminal, one per fork and three per full chunk
or reserved tail. The tails are the two inputs of each fork and the root. -/
def batches (a : Counts) :=
  2*a.terminals + a.forks + 3*(a.chunks + 2*a.forks + 1)

theorem batch_bound {B : Nat} (pos : 0 < B) (s : Tree) (big : B < nkeys s) :
    B * batches (count B s) ≤ 12*nkeys s := by
  obtain ⟨m,f,c,_,_⟩ := bounds pos s big
  have e := congrArg (B * ·) f
  simp only [batches,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm B 2,
    Nat.mul_left_comm B 3] at e ⊢
  omega

theorem large (s : Tree) (big : 32768 < nkeys s) :
    2048 * batches (count 32768 s) ≤ nkeys s ∧
    max (count 32768 s).largest (count 32768 s).pending ≤ 65536 := by
  have := batch_bound (by decide) s big
  obtain ⟨_,_,_,p,l⟩ := bounds (by decide) s big
  omega

end LinearMatroid.Skeleton
