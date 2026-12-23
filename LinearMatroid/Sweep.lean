import LinearMatroid.Sync

/-!
# Selection by descending binomial ranks

Layers are listed from low rank to high. Processing goes from the tail
to the head. Every node of higher rank has exactly one child at the
current rank. The new root slot may be empty. Heap order is the only
comparison hypothesis. The result holds even if keys repeat, counting
nodes with multiplicity.

The full enumeration `nodes` is for the specification. The sweep itself
calls the child map only on retained nodes, once per node per round.
A selector may be any correct linear selector, not necessarily a sort.
-/
namespace LinearMatroid.Sync.Sweep

structure Layer where
  child : Nat → Nat
  root : Option Nat

/-- Each node of higher rank and its child, plus the optional new root. -/
def extend (r : Layer) (xs : Bag) : Bag := xs ++ xs.map r.child ++ r.root.toList

def nodes : List Layer → Bag
  | [] => []
  | r :: rs => extend r (nodes rs)

def Heap : List Layer → Prop
  | [] => True
  | r :: rs => Heap rs ∧ ∀ x ∈ nodes rs, x < r.child x

abbrev Selector := Bag → Nat → Bag

def Correct (select : Selector) : Prop :=
  ∀ xs k, k ≤ xs.length → (select xs k).Perm (cut xs k).deleted

def sweep (select : Selector) (b : Nat) : List Layer → Bag
  | [] => []
  | r :: rs =>
    let candidates := extend r (sweep select b rs)
    select candidates (min b candidates.length)

private theorem partition (xs : Bag) (b : Nat) :
    ((cut xs b).deleted ++ (cut xs b).live).Perm xs := by
  simp only [cut, List.take_append_drop]
  exact List.mergeSort_perm _ _

private theorem ge_of_zero {xs : Bag} {t : Nat} (h : low t xs = 0) :
    ∀ x ∈ xs, t ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [low_cons] at h
    rw [List.forall_mem_cons]
    split at h <;> exact ⟨by omega, ih (by omega)⟩

/-- An excluded child costs nothing at an unsaturated threshold. Its
parent was excluded and therefore already at or above the threshold. -/
private theorem hidden {xs : Bag} {r : Layer} {t : Nat}
    (h : low t xs = 0) (ord : ∀ x ∈ xs, x < r.child x) :
    low t (xs.map r.child) = 0 := by
  apply low_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact Nat.le_trans (ge_of_zero h x hx) (Nat.le_of_lt (ord x hx))

/-- The core round lemma. Only children of old winners have to be read. -/
theorem round_low {r : Layer} {xs kept : Bag} {b : Nat}
    (ord : ∀ x ∈ xs, x < r.child x)
    (prev : kept.Perm (cut xs b).deleted) (t : Nat) :
    min b (low t (extend r kept)) = min b (low t (extend r xs)) := by
  have old : low t kept = min b (low t xs) :=
    (low_perm prev t).trans (low_cut xs b t).2
  simp only [extend, low_app]
  by_cases sat : b ≤ low t xs
  · omega
  have p := partition xs b
  have hz : low t (cut xs b).live = 0 := by rw [(low_cut _ _ _).1]; omega
  have hiddenZero : low t ((cut xs b).live.map r.child) = 0 :=
    hidden (r := r) hz (fun x hx => ord x (p.subset (List.mem_append_right _ hx)))
  have eq := low_perm (p.map r.child) t
  rw [List.map_append, low_app, hiddenZero, Nat.add_zero] at eq
  have := low_perm (prev.map r.child) t
  omega

/-- Any correct selector on a candidate list, even when it has fewer than
b entries, produces the full answer at this rank. -/
theorem round {select : Selector} (sel : Correct select) {r : Layer}
    {xs kept : Bag} {b : Nat} (ord : ∀ x ∈ xs, x < r.child x)
    (prev : kept.Perm (cut xs b).deleted) :
    let c := extend r kept
    (select c (min b c.length)).Perm (cut (extend r xs) b).deleted := by
  dsimp only
  apply (sel _ _ (Nat.min_le_right _ _)).trans
  apply perm_of_low
  intro t
  rw [(low_cut _ _ t).2, (low_cut _ _ t).2, ← round_low ord prev]
  have := low_le t (extend r kept)
  omega

theorem sweep_correct {select : Selector} (sel : Correct select) (b : Nat)
    {rs : List Layer} (h : Heap rs) :
    (sweep select b rs).Perm (cut (nodes rs) b).deleted := by
  induction rs with
  | nil => simp [sweep,nodes,cut]
  | cons r rs ih =>
    rw [Heap] at h
    exact round sel h.2 (ih h.1)

/-- Logical contents of the leftover forest. Unexposed descendants of
an excluded parent are carried by its intact subtree. This list is for
accounting and is never traversed by the selection algorithm. -/
def remainder (select : Selector) (b : Nat) : List Layer → Bag
  | [] => []
  | r :: rs =>
    let misses := remainder select b rs
    let c := extend r (sweep select b rs)
    misses ++ misses.map r.child ++ (cut c b).live

private theorem conservation {select : Selector} (sel : Correct select) (b : Nat)
    (rs : List Layer) :
    (sweep select b rs ++ remainder select b rs).Perm (nodes rs) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    apply perm_of_low
    intro t
    let c := extend r (sweep select b rs)
    have l := low_perm ih t
    have m := low_perm (ih.map r.child) t
    have z := low_perm (sel c (min b c.length) (Nat.min_le_right _ _)) t
    rw [(low_cut _ _ _).2] at z
    have q := low_le t c
    have u := (low_cut c b t).1
    rw [sweep,remainder,nodes]
    dsimp only
    have e : low t c = low t (sweep select b rs) +
        low t ((sweep select b rs).map r.child) + low t r.root.toList := by
      simp only [c,extend,low_app]
    rw [List.map_append, low_app] at m
    rw [low_app] at l
    change low t (select c (min b c.length) ++
      (remainder select b rs ++ (remainder select b rs).map r.child ++
      (cut c b).live)) = low t (extend r (nodes rs))
    simp only [extend, low_app]
    omega

/-- Both the removed keys and the leftover forest match exact batch
deletion. This is the same contract used by Sync.sync_correct. -/
theorem batch_correct {select : Selector} (sel : Correct select) (b : Nat)
    {rs : List Layer} (h : Heap rs) :
    Same ⟨remainder select b rs, sweep select b rs⟩ (cut (nodes rs) b) := by
  have chosen := sweep_correct sel b h
  refine ⟨perm_of_low ?_, chosen⟩
  intro t
  have source := low_perm (conservation sel b rs) t
  have target := low_perm (partition (nodes rs) b) t
  have := low_perm chosen t
  rw [low_app] at source target
  dsimp only
  omega

/-- Total number of entries passed to the selector over all rounds. -/
def volume (select : Selector) (b : Nat) : List Layer → Nat
  | [] => 0
  | r :: rs => (extend r (sweep select b rs)).length + volume select b rs

private theorem width (r : Layer) (xs : Bag) :
    (extend r xs).length = 2*xs.length + r.root.toList.length := by
  simp [extend]; omega

theorem volume_le {select : Selector} (sel : Correct select) (b : Nat)
    {rs : List Layer} (h : Heap rs) :
    volume select b rs ≤ sweepCost b (nodes rs).length rs.length := by
  induction rs with
  | nil => simp [volume,sweepCost]
  | cons r rs ih =>
    rw [Heap] at h
    specialize ih h.1
    have cnt := (sweep_correct sel b h.1).length_eq
    simp only [cut,List.length_take,List.length_mergeSort] at cnt
    have slot : r.root.toList.length ≤ 1 := by cases r.root <;> simp
    have half : (nodes (r::rs)).length / 2 = (nodes rs).length := by
      rw [nodes,width]; omega
    rw [volume,List.length_cons,sweepCost,half,nodes,width,width]
    omega

theorem volume_charge {select : Selector} (sel : Correct select) {b : Nat} (hb : 0 < b)
    {rs : List Layer} (h : Heap rs) :
    volume select b rs ≤ 4 * charge (nodes rs).length b :=
  Nat.le_trans (volume_le sel b h) (sweep_charge b _ _ hb)

end LinearMatroid.Sync.Sweep
