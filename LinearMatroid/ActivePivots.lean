import LinearMatroid.PivotScreen
import LinearMatroid.RankProfile

/-! Reciprocal elimination only changes improving edges across an
improving rectangle. The number of live boundaries is paid by pivots. -/
namespace LinearMatroid.ActivePivots
variable {α : Type}

def active (p : α → Nat) (E : α → α → Prop) (x y : α) := E x y ∧ p y < p x

theorem rectangle (p : α → Nat) (E N : α → α → Prop) (x y u v : α)
    (row : ∀ j, E x j → p y ≤ p j)
    (col : ∀ i, E i y → p i ≤ p x)
    (fill : ¬ (N u v ↔ E u v) → E u y ∧ E x v)
    (diff : ¬ (active p N u v ↔ active p E u v)) :
    active p E u y ∧ active p E x v := by
  have ne : ¬ (N u v ↔ E u v) := by unfold active at *; grind
  obtain ⟨a,b⟩ := fill ne
  have := row v b
  have := col u a
  unfold active at *
  grind

/-- If a row avoids the entire batch initially, it stays unchanged
on all surviving columns. The step rule applies to active edges. -/
theorem unchanged [Inhabited α] (L : List α) (nd : L.Nodup) (E : Nat → α → Prop)
    (avoid : ∀ y ∈ L, ¬ E 0 y)
    (step : ∀ i, i < L.length → ∀ y ∉ L.take (i+1),
      ¬ (E (i+1) y ↔ E i y) → E i L[i]!)
    :
    ∀ y ∉ L, E L.length y ↔ E 0 y := by
  suffices ∀ n ≤ L.length, ∀ y ∉ L.take n, E n y ↔ E 0 y by
    simpa using this L.length (Nat.le_refl _)
  intro n
  induction n with
  | zero => simp
  | succ i ih =>
    intro hi y hy
    have ht : i < L.length := hi
    have sub : L.take i ⊆ L.take (i+1) := by
      have eq : (L.take (i+1)).take i = L.take i := by rw [List.take_take]; simp
      rw [← eq]; exact List.take_subset _ _
    have he := ih (by omega) y (fun h => hy (sub h))
    by_cases rep : L[i]! ∈ L.take i
    · have eq := List.take_append_drop i L
      have nodup : (L.take i ++ L.drop i).Nodup := by rw [eq]; exact nd
      have hm : L[i]! ∈ L.drop i := by
        rw [getElem!_pos L i ht, List.drop_eq_getElem_cons ht]
        exact List.mem_cons_self
      exact False.elim ((List.nodup_append.mp nodup).2.2 _ rep _ hm rfl)
    have hn := ih (by omega) L[i]! rep
    have hm : L[i]! ∈ L := by rw [getElem!_pos L i ht]; exact List.getElem_mem ht
    have := avoid _ hm
    have := step i ht y hy
    grind

/-- With c certified labels, the nominations from them give c
directed edges, with exactly r duplicates after forgetting direction.
Every still unknown changed vertex also nominates into this set. -/
theorem boundary (c e r openCount unknown : Nat)
    (arrows : c ≤ e+r) (slack : 2*e + openCount ≤ 2*c)
    (extra : 2*e + unknown ≤ 2*c) :
    openCount ≤ 2*r ∧ unknown ≤ 2*r := by omega

theorem awake (r loose adjacent unknown common live : Nat)
    (ends : loose ≤ 2*r) (near : adjacent ≤ 2*r)
    (miss : unknown ≤ 2*r)
    (count : live ≤ common + loose + adjacent + unknown) :
    live ≤ common + 6*r := by omega

/-- Pairs are taken on the unknowns in both orientations. -/
theorem halve (a next pairs singles unknown kept r : Nat)
    (size : 2*pairs + singles ≤ a+unknown)
    (few : unknown ≤ 2*r) (one : singles ≤ 2*r)
    (screen : kept ≤ 4*r) (survive : next ≤ pairs + singles + kept) :
    2*next ≤ a + 12*r := by omega

theorem bill (live nextLive a next k rest r : Nat)
    (start : a ≤ live) (front : nextLive ≤ next + 6*r)
    (step : 2*next ≤ a+12*r) (pivot : rest+r = k) :
    live + (2*nextLive + 24*rest) ≤ 2*live + 24*k := by omega
end LinearMatroid.ActivePivots
