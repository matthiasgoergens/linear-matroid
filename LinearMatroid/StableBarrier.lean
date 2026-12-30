import LinearMatroid.UnionBarrier
import LinearMatroid.PermCount

/-! The graphic reduction supplies m-1-i dummy predecessors and
one predecessor per data label in a slot strictly before i. -/
namespace LinearMatroid.StableBarrier
open UnionBarrier PermCount
abbrev Slots := Nat → Nat
def covered (m : Nat) (f : Slots) : Prop :=
  ∀ i < m, 1 + (m-1-i) + early f i (List.range m) ≤ m
def slot (l : List Nat) : Slots := fun x => l[x]?.getD 0

private theorem counts {m : Nat} {l : List Nat} (p : l.Perm (List.range m))
    (i : Nat) (hi : i ≤ m) : early (slot l) i (List.range m) = i := by
  have len := p.length_eq
  rw [List.length_range] at len
  have eq : (List.range m).map (slot l) = l := by
    apply List.ext_getElem (by simp [len])
    intro j h hj
    simp [List.getElem_range, slot, List.getElem?_eq_getElem hj]
  change ((List.range m).countP ((fun x => decide (x < i)) ∘ slot l)) = i
  rw [← List.countP_map, eq, p.countP_eq]
  clear p len eq l
  induction m with
  | zero => simp [show i = 0 by omega]
  | succ m ih =>
    by_cases h : i ≤ m
    · rw [List.range_succ, List.countP_append, ih h]
      simp [Nat.not_lt.mpr h]
    · have e : i = m+1 := by omega
      conv => rhs; rw [e, ← List.length_range (n := m+1)]
      apply List.countP_eq_length.mpr
      intro a ha
      simp [e, List.mem_range.mp ha]

def mix (f g : Slots) : Slots := fun x => min (f x) (g x)

private theorem forced {m : Nat} {l r : List Nat} (p : l.Perm (List.range m))
    (_q : r.Perm (List.range m)) (ok : covered m (mix (slot l) (slot r)))
    (x : Nat) (a : x < l.length) (b : x < r.length) : l[x] ≤ r[x] := by
  have hi := List.mem_range.mp (p.mem_iff.mp (List.getElem_mem a))
  have le := ok l[x] hi
  unfold mix at le
  apply Nat.le_of_not_lt
  intro h
  have bad := mixed (List.range m) (slot l) (slot r) l[x] (counts p _ (by omega))
    ⟨x, List.mem_range.mpr (by simpa [p.length_eq] using a),
      by simp [slot, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, h]⟩
  omega

/-- Count even just the YES leaves on alternating inputs. -/
theorem leaves {m : Nat} (leaf : Slots → Nat) (N : Nat)
    (bound : ∀ l, List.Perm l (List.range m) → leaf (slot l) < N)
    (correct : ∀ f g, covered m f → leaf f = leaf g → covered m g)
    (closed : ∀ f g, leaf f = leaf g → leaf f = leaf (mix f g)) :
    fact m ≤ N := by
  have good (l : List Nat) (p : l.Perm (List.range m)) : covered m (slot l) := by
    intro i hi
    rw [counts p i (by omega)]
    omega
  let ps := perms (List.range m)
  have nd : (ps.map (leaf ∘ slot)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (perms_nodup _ List.nodup_range)
    intro l r hl hr ne same
    have p := perms_perm _ _ hl
    have q := perms_perm _ _ hr
    apply ne
    change leaf (slot l) = leaf (slot r) at same
    apply List.ext_getElem (p.length_eq.trans q.length_eq.symm)
    intro x a b
    exact Nat.le_antisymm
      (forced p q (correct _ _ (good _ p) (closed _ _ same)) x a b)
      (forced q p (correct _ _ (good _ q) (closed _ _ same.symm)) x b a)
  have sub : ps.map (leaf ∘ slot) ⊆ List.range N := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bound _ (perms_perm _ _ hl))
  simpa [ps, perms_length] using nd.length_le_of_subset sub

end LinearMatroid.StableBarrier

namespace LinearMatroid.StableBarrier

/-- Each edge has a key monotone in its own slot, or a constant key.
A fixed tie break can be incorporated into the low digits. -/
structure Key where
  val : Slots → Nat
  meet : ∀ f g, val (mix f g) = min (val f) (val g)

inductive Tree where
  | stop
  | test (a b : Key) (yes no : Tree)

namespace Tree
def code : Tree → Slots → Nat
  | stop, _ => 0
  | test a b l r, f =>
    if a.val f < b.val f then 2 * l.code f else 2 * r.code f + 1

def depth : Tree → Nat
  | stop => 0
  | test _ _ l r => 1 + max l.depth r.depth

theorem limit (t : Tree) (f : Slots) : t.code f < 2^t.depth := by
  induction t with
  | stop => simp [code, depth]
  | test a b l r ih jh =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left l.depth r.depth)
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right l.depth r.depth)
    rw [depth, Nat.add_comm, Nat.pow_succ, code]
    split <;> omega

theorem closure (t : Tree) (f g : Slots) (h : t.code f = t.code g) :
    t.code f = t.code (mix f g) := by
  induction t with
  | stop => rfl
  | test a b l r ih jh =>
    simp only [code, a.meet, b.meet] at h ⊢
    by_cases u : a.val f < b.val f <;> by_cases v : a.val g < b.val g <;>
      simp only [u, v, ite_true, ite_false] at h ⊢
    · rw [ite_eq_left (by omega), ih (by omega)]
    · omega
    · omega
    · rw [ite_eq_right (by omega), jh (by omega)]

theorem lower {m : Nat} (t : Tree)
    (correct : ∀ f g, covered m f → t.code f = t.code g → covered m g) :
    PermCount.fact m ≤ 2^t.depth :=
  leaves t.code _ (fun _ _ => t.limit _) correct t.closure
end Tree
end LinearMatroid.StableBarrier
