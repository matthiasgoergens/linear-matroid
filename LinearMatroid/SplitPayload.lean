import LinearMatroid.ForestCount

namespace LinearMatroid.ForestCount

private def bits : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, x => decide (x%2 = 1) :: bits w (x/2)

private theorem bits_len (w x : Nat) : (bits w x).length = w := by
  induction w generalizing x <;> simp_all [bits]

private theorem bits_read (w x y : Nat) (a : x < 2^w) (b : y < 2^w)
    (eq : bits w x = bits w y) : x = y := by
  induction w generalizing x y with
  | zero => simp at a b; omega
  | succ w ih =>
    simp only [Nat.pow_succ] at a b
    simp only [bits, List.cons.injEq, decide_eq_decide] at eq
    have := ih (x/2) (y/2) (by omega) (by omega) eq.2
    omega

variable {n w H : Nat}

private def pack (w : Nat) (f : Fin n → Nat) (vs : List (Fin n)) :=
  vs.flatMap (fun x => bits w (f x))

private theorem pack_read (x y : Fin n → Nat) (a : ∀ i, x i < 2^w)
    (b : ∀ i, y i < 2^w) (vs : List (Fin n))
    (eq : pack w x vs = pack w y vs) : ∀ i ∈ vs, x i = y i := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [pack, List.flatMap_cons] at eq
    obtain ⟨h, t⟩ := List.append_inj eq (by simp [bits_len])
    exact List.forall_mem_cons.mpr ⟨bits_read w _ _ (a v) (b v) h, ih t⟩

/-- Slots are public given the forest. Unused edge and root slots
are padded. Level d keeps edges with split time at least d. -/
structure Signal (n H : Nat) where
  time : Fin n → Nat
  bound : ∀ i, time i ≤ H
  root : Fin n → Bool
  bit : Fin n → Nat → Bool

def Signal.payload (s : Signal n H) (w : Nat) :=
  (List.finRange n).map s.root ++ pack w s.time (List.finRange n)

theorem Signal.width (s : Signal n H) (w : Nat) :
    (s.payload w).length = n + n*w := by
  simp [payload, pack, List.length_flatMap, bits_len, List.map_const', List.sum_replicate_nat]

theorem Signal.read (s t : Signal n H) (large : H < 2^w)
    (eq : s.payload w = t.payload w) : s.root = t.root ∧ s.time = t.time := by
  unfold payload at eq
  obtain ⟨r, p⟩ := List.append_inj eq (by simp)
  exact ⟨funext fun i => List.map_inj_left.mp r i (List.mem_finRange i),
    funext fun i => pack_read _ _ (fun j => Nat.lt_of_le_of_lt (s.bound j) large)
      (fun j => Nat.lt_of_le_of_lt (t.bound j) large) _ p i (List.mem_finRange i)⟩

/-- The public layout may depend on the recovered forest and split
times. Both orientations of each edge may be included. -/
structure Layout (n : Nat) where
  edge : Fin n → Fin n → Fin n → Prop
  seed : Nat → Fin n → Fin n → Prop
  ask : Nat → Fin n → Prop

def Layout.Covers (l : Layout n) (time : Fin n → Nat) :=
  ∀ d x, l.ask d x → ∀ P : Fin n → Prop,
    (∀ i v, l.seed d i v → P v) →
    (∀ i u v, l.edge i u v → d ≤ time i → P u → P v) → P x

structure Fits (l : Layout n) (s : Signal n H) : Prop where
  covers : l.Covers s.time
  roots : ∀ d i v, l.seed d i v → s.bit v d = s.root i
  depth : ∀ d x, l.ask d x → d < H
  flips : ∀ d, d < H → ∀ i u v, l.edge i u v → d ≤ s.time i →
    (s.bit u d = s.bit v d ↔ d < s.time i)

theorem agree {l : Layout n} {s t : Signal n H} (a : Fits l s) (b : Fits l t)
    (r : s.root = t.root) (e : s.time = t.time) :
    ∀ d x, l.ask d x → s.bit x d = t.bit x d := by
  intro d x q
  apply a.covers d x q (fun v => s.bit v d = t.bit v d)
  · intro i v h
    rw [a.roots d i v h, b.roots d i v h, r]
  · intro i u v h keep eq
    have ha := a.flips d (a.depth d x q) i u v h keep
    have hb := b.flips d (a.depth d x q) i u v h (e ▸ keep)
    rw [e, eq] at ha
    have same := ha.trans hb.symm
    revert same
    cases t.bit u d <;> cases s.bit v d <;> cases t.bit v d <;> simp

variable {ok : (Fin n → Bool) → Edges n → Prop} {tie : Edges n → Nat}

def attach (a : Record n 0 ok tie) (s : Signal n H) (w : Nat) :
    Record n (n+n*w) ok tie :=
  { a with data := s.payload w, width := s.width w }

/-- Counting interface for the split client. It suffices to give for
each trace a forest and a layout covering every requested bit, with
at most n root slots and n edge slots, and to show that the answers
to the public requests determine the trace. -/
theorem splitCount {T : Type} (ts : List T) (nd : ts.Nodup)
    (header : T → Record n 0 ok tie) (signal : T → Signal n H)
    (layout : (Fin n → Bool) → Edges n → (Fin n → Nat) → Layout n)
    (fits : ∀ a, Fits (layout (header a).basis (header a).forest (signal a).time) (signal a))
    (ext : ∀ a b, (∀ d x, (layout (header a).basis (header a).forest
      (signal a).time).ask d x → (signal a).bit x d = (signal b).bit x d) → a = b)
    (large : H < 2^w) : ts.length ≤ 2^(5*n+n*w) := by
  rw [show 5*n+n*w = 4*n+(n+n*w) by omega]
  apply count ts nd (fun a => attach (header a) (signal a) w)
  intro a b g f p
  obtain ⟨r, e⟩ := Signal.read (signal a) (signal b) large p
  change (header a).basis = (header b).basis at g
  change (header a).forest = (header b).forest at f
  have hb := fits b
  rw [← g, ← f, ← e] at hb
  exact ext a b (agree (fits a) hb r e)

/-- Each level lists the sizes of the queried components. -/
theorem rootSlots (levels : List (List Nat)) (height : levels.length ≤ H)
    (disjoint : ∀ xs ∈ levels, xs.sum ≤ n)
    (big : ∀ xs ∈ levels, ∀ x ∈ xs, H < x) :
    (levels.map List.length).sum ≤ n := by
  have cost (xs : List Nat) (h : ∀ x ∈ xs, H < x) : xs.length * (H+1) ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
      rw [List.length_cons, Nat.succ_mul, List.sum_cons]
      have := ih ht
      omega
  have all : (levels.map List.length).sum * (H+1) ≤ levels.length*n := by
    clear height
    induction levels with
    | nil => simp
    | cons xs rest ih =>
      obtain ⟨d, ds⟩ := List.forall_mem_cons.mp disjoint
      obtain ⟨b, bs⟩ := List.forall_mem_cons.mp big
      rw [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons, Nat.succ_mul]
      have := cost xs b
      have := ih ds bs
      omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos H)
  rw [Nat.mul_comm n]
  exact Nat.le_trans all (Nat.mul_le_mul_right n (by omega))

end LinearMatroid.ForestCount
