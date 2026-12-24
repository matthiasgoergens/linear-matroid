import LinearMatroid.SwapComponents

/-! Exactly which comparisons suffice in a fixed second round? -/
namespace LinearMatroid.SwapComponents
open Classical
noncomputable section
variable {α : Type} {p : α → α → Prop} {M : Rank α}

/-- Remove non-neighbours from a legal prefix as long as it still
contains a prescribed ideal on which x is available. -/
theorem trim (irr : ∀ x, ¬ p x x) (xs : List α) (ord : order p xs)
    (x : α) (A J : Mask α) (a : ideal p A) (xa : avail p A x)
    (j : ideal p J) (xj : avail p J x) (sub : Sub J A)
    (inside : ∀ y, A y → ¬ J y → y ∈ xs)
    (none : ∀ y, A y → ¬ J y → ¬ edge M p x y) :
    M.r (add x A) - M.r A = M.r (add x J) - M.r J := by
  induction xs generalizing A with
  | nil =>
    have : A = J := by
      funext y
      simp at inside
      exact propext ⟨inside y,sub y⟩
    rw [this]
  | cons y ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases diff : A y ∧ ¬J y
    · let D := erase A y
      have maxi (z : α) (hz : A z) (ne : z ≠ y) : ¬ p y z := by
        intro h
        exact first z ((List.mem_cons.mp (inside z hz (fun t => diff.2 (j y z h t)))).resolve_left ne) h
      have di : ideal p D := peel a maxi
      have av : avail p D y :=
        ⟨fun h => h.2 rfl,fun z h => ⟨a z y h diff.1, fun e => irr y (e ▸ h)⟩⟩
      have sd : Sub J D := fun z h => ⟨sub z h, fun e => diff.2 (e ▸ h)⟩
      have xd : avail p D x := ⟨fun h => xa.1 h.1, fun z h => sd z (xj.2 z h)⟩
      have h := ih tail D di xd sd
        (fun z hz n => (List.mem_cons.mp (inside z hz.1 n)).resolve_left hz.2)
        (fun z hz => none z hz.1)
      have eq : add y D = A := by funext z; unfold D erase add; grind
      have ne : x ≠ y := fun e => xa.1 (e.symm ▸ diff.1)
      have b : M.r (add x D) + M.r (add y D) ≤ M.r D + M.r (add x (add y D)) :=
        Nat.le_of_not_gt (fun g => none y diff.1 diff.2 ⟨ne,D,di,xd,av,g⟩)
      rw [eq] at b
      have := M.diminish x D A (fun _ h => h.1)
      omega
    · exact ih tail A a xa sub (fun z hz n =>
        (List.mem_cons.mp (inside z hz n)).resolve_left (by grind)) none

theorem local_decision (irr : ∀ x, ¬ p x x) (xs : List α) (ord : order p xs)
    (full : ∀ z, z ∈ xs) (x : α) (A J : Mask α) (a : ideal p A)
    (xa : avail p A x) (j : ideal p J) (xj : avail p J x)
    (same : ∀ y, edge M p x y → (A y ↔ J y)) :
    M.r A < M.r (add x A) ↔ M.r J < M.r (add x J) := by
  have c := idealsCap a j
  have xc : avail p (cap A J) x :=
    ⟨fun h => xa.1 h.1,fun z h => ⟨xa.2 z h,xj.2 z h⟩⟩
  have l := trim (M:=M) irr xs ord x A _ a xa c xc (fun _ h => h.1)
    (fun z _ _ => full z) (fun y h n e => n ⟨h,(same y e).mp h⟩)
  have r := trim (M:=M) irr xs ord x J _ j xj c xc (fun _ h => h.2)
    (fun z _ _ => full z) (fun y h n e => n ⟨(same y e).mpr h,h⟩)
  omega

def valid (p : α → α → Prop) (w : α → Nat) :=
  (∀ a b, w a = w b → a = b) ∧ (∀ a b, p a b → w a < w b)

def win (M : Rank α) (w : α → Nat) (x : α) :=
  let S := fun a => w a < w x
  M.r S < M.r (add x S)

def place (S : Mask α) (x y : α) (w : α → Nat) (n : Nat) (a : α) :=
  if S a then w a else if a = x then n else if a = y then n+1 else n+2+w a

theorem placed {w : α → Nat} {n : Nat} (hw : valid p w) (bound : ∀ a, w a < n)
    {S : Mask α} {x y : α} (i : ideal p S) (a : avail p S x) (b : avail p S y) :
    valid p (place S x y w n) := by
  unfold valid place at *
  unfold ideal at i
  unfold avail at a b
  constructor <;> intro u v <;> grind

theorem necessary {w : α → Nat} {n : Nat} (hw : valid p w) (bound : ∀ a, w a < n)
    {x y : α} (e : edge M p x y) :
    ∃ u v, valid p u ∧ valid p v ∧ win M u x ∧ ¬ win M v x ∧
      ∀ a b, ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
        (u a < u b ↔ v a < v b) := by
  obtain ⟨ne,S,i,a,b,h⟩ := e
  refine ⟨_,_,placed hw bound i a b,placed hw bound i b a,?_⟩
  have c := M.step x S
  have d := M.step x (add y S)
  have lo : (fun z => place S x y w n z < place S x y w n x) = S := by
    funext z; simp [place,a.1]; grind
  have hi : (fun z => place S y x w n z < place S y x w n x) = add y S := by
    funext z; simp [place,a.1,ne,add]; grind
  unfold win
  dsimp only
  rw [lo,hi]
  refine ⟨by omega,by omega,?_⟩
  intro z t skip
  unfold place
  grind

/-- Query sufficiency for one coordinate over all consistent weights. -/
theorem sufficient (xs : List α) (ord : order p xs) (full : ∀ z, z ∈ xs)
    {u v : α → Nat} (a : valid p u) (b : valid p v) (x : α)
    (agree : ∀ y, edge M p x y → (u y < u x ↔ v y < v x)) :
    win M u x ↔ win M v x := by
  have cut (w : α → Nat) (h : valid p w) :
      ideal p (fun z => w z < w x) ∧ avail p (fun z => w z < w x) x :=
    ⟨fun z t q r => Nat.lt_trans (h.2 z t q) r, Nat.lt_irrefl _, fun z => h.2 z x⟩
  exact local_decision (fun z h => Nat.lt_irrefl _ (a.2 z z h)) xs ord full x _ _
    (cut u a).1 (cut u a).2 (cut v b).1 (cut v b).2 agree

end
end LinearMatroid.SwapComponents
