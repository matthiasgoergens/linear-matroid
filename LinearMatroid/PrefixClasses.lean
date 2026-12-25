import LinearMatroid.EdgeTimes
import LinearMatroid.RootPacking

namespace LinearMatroid.PrefixClasses
open ForestCount MaskSpan
open scoped Classical
variable {n H : Nat}

/-- No Boolean cut separates the vertices. -/
def connected (E : Fin n × Fin n → Prop) (x y : Fin n) :=
  ∀ P : Fin n → Bool, (∀ e, E e → flat P e) → P x = P y

def live (F : Edges n) (t : Fin n → Nat) (d : Nat) (e : Fin n × Fin n) :=
  ∃ i : Fin n, F[i.val]? = some e ∧ d ≤ t i

def linked (F : Edges n) (t : Fin n → Nat) (d : Nat) := connected (live F t d)

theorem equivalence (F : Edges n) (t : Fin n → Nat) (d : Nat) :
    Equivalence (linked F t d) :=
  ⟨fun _ _ _ => rfl, fun h P a => (h P a).symm, fun h g P a => (h P a).trans (g P a)⟩

structure Input (graph : (Fin n → Bool) → Edges n) (H : Nat) where
  basis : Fin n → Bool
  W : Fin n → List Bool
  rank : Fin n → Fin n
  len : ∀ x, (W x).length = H
  orient : ∀ e ∈ graph basis, basis e.1 = true ∧ basis e.2 = false
  ordered : ∀ e ∈ graph basis, SplitCode.suffix n (W e.1) ≤ SplitCode.suffix n (W e.2) ∧
    (rank e.1).val < (rank e.2).val

variable {graph : (Fin n → Bool) → Edges n}

def Input.rel (a : Input graph H) (d : Nat) :=
  connected (fun e => e ∈ graph a.basis ∧ inside a.W d e)

def Input.asked (a : Input graph H) (d : Nat) (x : Fin n) :=
  d < H ∧ ∃ L : List (Fin n), L.Nodup ∧ H < L.length ∧ ∀ y ∈ L, a.rel d x y

abbrev Header (graph : (Fin n → Bool) → Edges n) :=
  Record n 0 (fun a => spans (graph a)) tie

structure Encodes (a : Input graph H) (r : Header graph) (t : Fin n → Nat) : Prop where
  span : ∀ d, d < H → ∀ x y, a.rel d x y → linked r.forest t d x y
  bound : ∀ i, t i ≤ H
  flip : ∀ d, d < H → ∀ e (i : Fin n), r.forest[i.val]? = some e → d ≤ t i →
      ((a.W e.1)[d]? = (a.W e.2)[d]? ↔ d < t i)

theorem encode (a : Input graph H) : ∃ r t, Encodes a r t := by
  obtain ⟨r, _, span⟩ := prefixRecord graph a.basis a.orient a.W a.rank a.len a.ordered
  obtain ⟨t, bound, spec⟩ := EdgeTimes.times r.forest r.small a.W a.len
  refine ⟨r, t, ?_, bound, ?_⟩
  · intro d hd x y rel P good
    apply rel P
    rintro e ⟨he, keep⟩
    apply span d P _ e he keep
    intro f hf inside'
    obtain ⟨i, h⟩ := List.getElem?_of_mem hf
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    let j : Fin n := ⟨i, Nat.lt_of_lt_of_le lt r.small⟩
    exact good f ⟨j, h, (spec f hf j h d (Nat.le_of_lt hd)).1.mp inside'⟩
  intro d hd e i hi
  exact (spec e (List.mem_iff_getElem?.mpr ⟨_, hi⟩) i hi d (Nat.le_of_lt hd)).2 hd

variable {a b : Input graph H} {r s : Header graph} {t : Fin n → Nat}

private theorem square (a b c d : Bool) (h : a = b ↔ c = d) :
    decide (some a = some c) = decide (some b = some d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem propagate (ha : Encodes a r t) (hb : Encodes b s t) (eq : r.forest = s.forest)
    {d : Nat} (hd : d < H) {x y : Fin n} (h : linked r.forest t d x y)
    (root : (a.W y)[d]? = (b.W y)[d]?) : (a.W x)[d]? = (b.W x)[d]? := by
  let P := fun z => decide ((a.W z)[d]? = (b.W z)[d]?)
  suffices P x = P y by simpa [P, root] using this
  apply h P
  rintro e ⟨i, hi, le⟩
  have fa := ha.flip d hd e i hi le
  rw [eq] at hi
  have iff := fa.trans (hb.flip d hd e i hi le).symm
  have lenA (z) : d < (a.W z).length := by rw [a.len]; exact hd
  have lenB (z) : d < (b.W z).length := by rw [b.len]; exact hd
  unfold flat P
  simp only [List.getElem?_eq_getElem (lenA _), List.getElem?_eq_getElem (lenB _)] at iff ⊢
  exact square _ _ _ _ (by simpa using iff)

noncomputable def roots (H : Nat) (F : Edges n) (t : Fin n → Nat) :=
  Classical.choose (RootPacking.pack (H := H) _ (equivalence F t))

def rootBit (W : Fin n → List Bool) (slots : List (Nat × Fin n)) (i : Fin n) :=
  match slots[i.val]? with
  | some (d,x) => (W x)[d]?.getD false
  | none => false

theorem read (ha : Encodes a r t) (hb : Encodes b s t) (eq : r.forest = s.forest)
    (bits : rootBit a.W (roots H r.forest t) = rootBit b.W (roots H s.forest t))
    (d : Nat) (x : Fin n) (ask : a.asked d x) : (a.W x)[d]? = (b.W x)[d]? := by
  obtain ⟨hd, L, nd, big, all⟩ := ask
  have sub : L ⊆ (List.finRange n).filter (fun y => decide (linked r.forest t d x y)) := by
    intro y hy
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (ha.span d hd x y (all y hy))⟩
  obtain ⟨bound, cover⟩ := Classical.choose_spec
    (RootPacking.pack (H := H) _ (equivalence r.forest t))
  obtain ⟨v, hv, link⟩ := cover d hd x (Nat.lt_of_lt_of_le big (nd.length_le_of_subset sub))
  apply propagate ha hb eq hd link
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← eq] at bits
  have bit := congrFun bits ⟨i, Nat.lt_of_lt_of_le lt bound⟩
  have la : d < (a.W v).length := by rw [a.len]; exact hd
  have lb : d < (b.W v).length := by rw [b.len]; exact hd
  change (roots H r.forest t)[i]? = some (d,v) at hi
  simpa [rootBit, hi, List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb] using bit

/-- Count arbitrary adaptive traces from large prefix components.
No public enumeration of the queried components is assumed. -/
theorem count {T : Type} (ts : List T) (nd : ts.Nodup) (input : T → Input graph H)
    (ext : ∀ u v, (∀ d x, (input u).asked d x →
      ((input u).W x)[d]? = ((input v).W x)[d]?) → u = v)
    {w : Nat} (large : H < 2^w) : ts.length ≤ 2^(5*n+n*w) := by
  let head := fun u => Classical.choose (encode (input u))
  let time := fun u => Classical.choose (Classical.choose_spec (encode (input u)))
  have ok (u) : Encodes (input u) (head u) (time u) :=
    Classical.choose_spec (Classical.choose_spec (encode (input u)))
  let sig := fun u => (⟨time u, (ok u).bound,
    rootBit (input u).W (roots H (head u).forest (time u)),
    fun x d => ((input u).W x)[d]?.getD false⟩ : Signal n H)
  rw [show 5*n+n*w = 4*n+(n+n*w) by omega]
  apply ForestCount.count ts nd (fun u => attach (head u) (sig u) w)
  intro u v _ forest payload
  obtain ⟨bits, times⟩ := Signal.read (sig u) (sig v) large payload
  change time u = time v at times
  change rootBit _ (roots H _ (time u)) = rootBit _ (roots H _ (time v)) at bits
  rw [← times] at bits
  exact ext u v (read (ok u) (times.symm ▸ ok v : Encodes (input v) (head v) (time u)) forest bits)

end LinearMatroid.PrefixClasses
