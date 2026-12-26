import LinearMatroid.Cover

/-! The combinatorial core of the adapted-basis theorem: an improving
graph whose cuts are covered by small symmetric differences has small
pathwidth.

Labels are natural numbers in cheap-first order, the prefix `A_p` is
`{v | v < p}`, and `Z p` is a set attached to the cut `p`.
`S Z p = A_p Δ Z p`. The improving graph is a relation `E b x` (read:
`b ∈ B`, `x ∉ B`, `b` on the fundamental circuit of `x`); only edges
with `x < b` are used.

Formalised:

* `cover`: every edge crossing the cut `p` has an endpoint in `S Z p`.
* `bag_self`, `edge_bag`, `bag_contiguous`: the bags
  `Bag Z p = S Z p ∪ S Z (p+1) ∪ {p}`, `p < n`, form a path
  decomposition (vertex containment, edge containment, contiguity).
* `bag_size_le`: a bag has at most `2k + 1` elements when the two
  symmetric differences have at most `k`.
* `adapted_path_decomposition`: the three together.

Not formalised: there is no matroid, basis, circuit or flat here.
Adaptedness (`Adapted`: an edge `(b, x)` crossing the cut `p` with
`x ∈ Z p` has `b ∈ Z p`) and the chain condition `Z p ⊆ Z (p+1)` enter
as hypotheses. The chain condition is used for contiguity only; cover
and edge containment do not need it. -/
namespace LinearMatroid.AdaptedBasis
open Classical

/-- `v ∈ A_p Δ Z p`, where `A_p = {v | v < p}`. -/
def S (Z : Nat → Mask Nat) (p : Nat) : Mask Nat :=
  fun v => (v < p ∧ ¬ Z p v) ∨ (p ≤ v ∧ Z p v)

/-- The bag at `p`: `S_p ∪ S_{p+1} ∪ {p}`. -/
def Bag (Z : Nat → Mask Nat) (p : Nat) : Mask Nat :=
  fun v => S Z p v ∨ S Z (p + 1) v ∨ v = p

/-- An edge `(b, x)` crossing the cut `p` with `x ∈ Z p` has `b ∈ Z p`. -/
def Adapted (E : Nat → Nat → Prop) (Z : Nat → Mask Nat) : Prop :=
  ∀ p b x, E b x → x < p → p ≤ b → Z p x → Z p b

variable {E : Nat → Nat → Prop} {Z : Nat → Mask Nat}

theorem S_of_lt {p v : Nat} (h : v < p) : S Z p v ↔ ¬ Z p v := by
  constructor
  · intro s
    rcases s with s | s
    · exact s.2
    · omega
  · intro nz; exact Or.inl ⟨h,nz⟩

theorem S_of_le {p v : Nat} (h : p ≤ v) : S Z p v ↔ Z p v := by
  constructor
  · intro s
    rcases s with s | s
    · omega
    · exact s.2
  · intro z; exact Or.inr ⟨h,z⟩

/-! ### Cover -/

/-- Conclusion 1: every edge crossing the cut `p` has an endpoint in
`S_p`. -/
theorem cover (ad : Adapted E Z) {p b x : Nat} (e : E b x) (xp : x < p) (pb : p ≤ b) :
    S Z p x ∨ S Z p b := by
  by_cases zx : Z p x
  · exact Or.inr ((S_of_le pb).mpr (ad p b x e xp pb zx))
  · exact Or.inl ((S_of_lt xp).mpr zx)

/-! ### Path decomposition -/

/-- (i) Every vertex is in its own bag. -/
theorem bag_self (Z : Nat → Mask Nat) (v : Nat) : Bag Z v v := Or.inr (Or.inr rfl)

/-- Scanning the cuts `x+1, …, x+1+d`: either some bag in `[x, x+d]`
already holds both ends, or `b` has not entered `Z` yet. -/
theorem edge_scan (ad : Adapted E Z) {b x : Nat} (e : E b x) (d : Nat) (le : x + 1 + d ≤ b) :
    (∃ p, x ≤ p ∧ p ≤ x + d ∧ Bag Z p x ∧ Bag Z p b) ∨ ¬ Z (x + 1 + d) b := by
  induction d with
  | zero =>
    by_cases zb : Z (x + 1) b
    · exact Or.inl ⟨x,Nat.le_refl _,by omega,bag_self Z x,
        Or.inr (Or.inl ((S_of_le (by omega)).mpr zb))⟩
    · exact Or.inr zb
  | succ d ih =>
    rcases ih (by omega) with ⟨p,xp,pd,hx,hb⟩ | nz
    · exact Or.inl ⟨p,xp,by omega,hx,hb⟩
    · by_cases zb : Z (x + 1 + (d + 1)) b
      · refine Or.inl ⟨x + 1 + d,by omega,by omega,?_,?_⟩
        · exact Or.inl ((S_of_lt (by omega)).mpr
            (fun zx => nz (ad _ b x e (by omega) (by omega) zx)))
        · exact Or.inr (Or.inl ((S_of_le (p := x + 1 + d + 1) (by omega)).mpr zb))
      · exact Or.inr zb

/-- (ii) Every edge `(b, x)` with `x < b` has both ends in a common
bag, and that bag lies in `[x, b]`. No chain condition is needed. -/
theorem edge_bag (ad : Adapted E Z) {b x : Nat} (e : E b x) (xb : x < b) :
    ∃ p, x ≤ p ∧ p ≤ b ∧ Bag Z p x ∧ Bag Z p b := by
  obtain ⟨d,rfl⟩ : ∃ d, b = x + 1 + d := ⟨b - (x + 1),by omega⟩
  rcases edge_scan ad e d (Nat.le_refl _) with ⟨p,xp,pd,hx,hb⟩ | nz
  · exact ⟨p,xp,by omega,hx,hb⟩
  · refine ⟨x + 1 + d,by omega,Nat.le_refl _,?_,bag_self Z _⟩
    exact Or.inl ((S_of_lt (by omega)).mpr
      (fun zx => nz (ad _ _ x e (by omega) (Nat.le_refl _) zx)))

/-- The chain `Z_0 ⊆ Z_1 ⊆ … ⊆ Z_n`. -/
def Nested (Z : Nat → Mask Nat) (n : Nat) : Prop :=
  ∀ p, p < n → ∀ v, Z p v → Z (p + 1) v

theorem nested_mono {n : Nat} (ch : Nested Z n) {p q v : Nat} (pq : p ≤ q) (qn : q ≤ n)
    (z : Z p v) : Z q v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le pq
  induction d with
  | zero => exact z
  | succ d ih => exact ch (p + d) (by omega) v (ih (by omega) (by omega))

/-- Below `v` the occurrences of `v` in `S` are closed upwards. -/
theorem S_up {n : Nat} (ch : Nested Z n) {p q v : Nat} (pq : p ≤ q) (qv : q ≤ v) (qn : q ≤ n)
    (s : S Z p v) : S Z q v :=
  (S_of_le qv).mpr (nested_mono ch pq qn ((S_of_le (by omega)).mp s))

/-- Above `v` the occurrences of `v` in `S` are closed downwards. -/
theorem S_down {n : Nat} (ch : Nested Z n) {q r v : Nat} (vq : v < q) (qr : q ≤ r) (rn : r ≤ n)
    (s : S Z r v) : S Z q v :=
  (S_of_lt vq).mpr (fun z => (S_of_lt (by omega)).mp s (nested_mono ch qr rn z))

/-- The cuts `p ≤ n` with `v ∈ S_p` form an interval. -/
theorem S_contiguous {n : Nat} (ch : Nested Z n) {p q r v : Nat} (pq : p ≤ q) (qr : q ≤ r)
    (rn : r ≤ n) (sp : S Z p v) (sr : S Z r v) : S Z q v := by
  by_cases qv : q ≤ v
  · exact S_up ch pq qv (by omega) sp
  · exact S_down ch (by omega) qr rn sr

/-- (iii) The bags `p < n` holding a given vertex form an interval. -/
theorem bag_contiguous {n : Nat} (ch : Nested Z n) {p q r v : Nat} (pq : p ≤ q) (qr : q ≤ r)
    (rn : r < n) (hp : Bag Z p v) (hr : Bag Z r v) : Bag Z q v := by
  by_cases e : v = q
  · exact Or.inr (Or.inr e)
  -- An occurrence in `S` at `p' ∈ {p, p+1}`, or `v = p`.
  have left : (∃ p', p ≤ p' ∧ p' ≤ p + 1 ∧ p' ≤ n ∧ S Z p' v) ∨ v = p := by
    rcases hp with s | s | s
    · exact Or.inl ⟨p,by omega,by omega,by omega,s⟩
    · exact Or.inl ⟨p + 1,by omega,by omega,by omega,s⟩
    · exact Or.inr s
  have right : (∃ r', r ≤ r' ∧ r' ≤ n ∧ S Z r' v) ∨ v = r := by
    rcases hr with s | s | s
    · exact Or.inl ⟨r,by omega,by omega,s⟩
    · exact Or.inl ⟨r + 1,by omega,by omega,s⟩
    · exact Or.inr s
  rcases left with ⟨p',pp,pp1,pn,sp⟩ | vp
  · by_cases pq' : p' ≤ q
    · rcases right with ⟨r',rr,rn',sr⟩ | vr
      · exact Or.inl (S_contiguous ch pq' (by omega) rn' sp sr)
      · exact Or.inl (S_up ch pq' (by omega) (by omega) sp)
    · have : p' = q + 1 := by omega
      subst this
      exact Or.inr (Or.inl sp)
  · rcases right with ⟨r',rr,rn',sr⟩ | vr
    · exact Or.inl (S_down ch (by omega) (by omega) rn' sr)
    · omega

/-! ### Bag size -/

theorem size_or_le (P Q : Mask Nat) (xs : List Nat) :
    sizeOfMask (fun v => P v ∨ Q v) xs ≤ sizeOfMask P xs + sizeOfMask Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [sizeOfMask,tally] at ih ⊢
    by_cases p : P x <;> by_cases q : Q x <;>
      simp only [p,q,ite_true,ite_false,or_self,or_true,true_or] <;> omega

theorem size_absent (p : Nat) (xs : List Nat) (h : p ∉ xs) :
    sizeOfMask (fun v => v = p) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have ne : ¬ x = p := fun e => h (e ▸ List.mem_cons_self)
    have := ih (fun m => h (List.mem_cons_of_mem _ m))
    simp only [sizeOfMask,tally] at this ⊢
    simp only [ne,ite_false]; omega

theorem size_single_le (p : Nat) (xs : List Nat) (nd : xs.Nodup) :
    sizeOfMask (fun v => v = p) xs ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    have nd' := List.nodup_cons.mp nd
    have := ih nd'.2
    by_cases e : x = p
    · have := size_absent p t (e ▸ nd'.1)
      simp only [sizeOfMask,tally] at this ⊢
      simp only [e,ite_true]; omega
    · simp only [sizeOfMask,tally] at this ⊢
      simp only [e,ite_false]; omega

/-- Conclusion 3: a bag has at most `|S_p| + |S_{p+1}| + 1` elements.
Sizes are taken inside a duplicate-free ground list `xs`. -/
theorem bag_size_le_add (Z : Nat → Mask Nat) (p : Nat) (xs : List Nat) (nd : xs.Nodup) :
    sizeOfMask (Bag Z p) xs ≤ sizeOfMask (S Z p) xs + sizeOfMask (S Z (p + 1)) xs + 1 := by
  have a := size_or_le (S Z p) (fun v => S Z (p + 1) v ∨ v = p) xs
  have b := size_or_le (S Z (p + 1)) (fun v => v = p) xs
  have c := size_single_le p xs nd
  show sizeOfMask (fun v => S Z p v ∨ S Z (p + 1) v ∨ v = p) xs ≤ _
  omega

/-- If every `S_p`, `p ≤ n`, has at most `k` elements then every bag
`p < n` has at most `2k + 1`. -/
theorem bag_size_le (Z : Nat → Mask Nat) (n k : Nat) (xs : List Nat) (nd : xs.Nodup)
    (small : ∀ p, p ≤ n → sizeOfMask (S Z p) xs ≤ k) {p : Nat} (pn : p < n) :
    sizeOfMask (Bag Z p) xs ≤ 2 * k + 1 := by
  have := bag_size_le_add Z p xs nd
  have := small p (by omega)
  have := small (p + 1) (by omega)
  omega

/-! ### Theorem A -/

/-- Theorem A, combinatorial core. For labels `0, …, n−1`, an improving
graph `E` whose edges `(b, x)` have `x < b < n`, adapted sets `Z p`
forming a chain, and `|S_p| ≤ k` for all `p ≤ n`: the bags
`Bag Z p`, `p < n`, are a path decomposition of `E` of width at most
`2k`. -/
theorem adapted_path_decomposition (E : Nat → Nat → Prop) (Z : Nat → Mask Nat) (n k : Nat)
    (xs : List Nat) (nd : xs.Nodup)
    (range : ∀ b x, E b x → x < b ∧ b < n)
    (ad : Adapted E Z) (ch : Nested Z n)
    (small : ∀ p, p ≤ n → sizeOfMask (S Z p) xs ≤ k) :
    (∀ v, v < n → Bag Z v v) ∧
    (∀ b x, E b x → ∃ p, p < n ∧ Bag Z p x ∧ Bag Z p b) ∧
    (∀ p q r v, p ≤ q → q ≤ r → r < n → Bag Z p v → Bag Z r v → Bag Z q v) ∧
    (∀ p, p < n → sizeOfMask (Bag Z p) xs ≤ 2 * k + 1) := by
  refine ⟨fun v _ => bag_self Z v,?_,?_,?_⟩
  · intro b x e
    have r := range b x e
    obtain ⟨p,_,pb,hx,hb⟩ := edge_bag ad e r.1
    exact ⟨p,by omega,hx,hb⟩
  · intro p q r v pq qr rn hp hr
    exact bag_contiguous ch pq qr rn hp hr
  · intro p pn
    exact bag_size_le Z n k xs nd small pn

end LinearMatroid.AdaptedBasis
