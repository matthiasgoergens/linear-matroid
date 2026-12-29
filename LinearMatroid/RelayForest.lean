import LinearMatroid.GapCode

/-! Join attaches the root of the second tree to the first root.
Each vertex carries a public demand and a hidden word. -/
namespace LinearMatroid.RelayForest
open GapCode

inductive Tree where
  | vertex (demand : Nat) (word : Nat → Bool)
  | join (parent child : Tree) (capacity : Nat)
open Tree

def root : Tree → Nat → Bool
  | vertex _ w => w
  | join p _ _ => root p

def reach : Tree → Nat
  | vertex j _ => j
  | join p q s => max (reach p) (min (reach q) s)

def agree (u v : Nat → Bool) (k : Nat) := ∀ d < k, u d = v d

def valid : Tree → Prop
  | vertex _ _ => True
  | join p q s => valid p ∧ valid q ∧ agree (root p) (root q) s

inductive Same : Tree → Tree → Prop where
  | vertex {j u v} : Same (.vertex j u) (.vertex j v)
  | join {p q a b s t} : Same p a → Same q b → Same (.join p q s) (.join a b t)

def literal (w : Nat → Bool) (start len : Nat) : Bits :=
  (List.range len).map (fun i => w (start+i))

def output : Tree → List Bits
  | vertex j w => [literal w 0 j]
  | join p q _ => output p ++ output q

def body : Tree → Bits
  | vertex _ _ => []
  | join p q s =>
    let k := min (reach q) s
    let d := reach q - k
    body p ++ (body q ++ (unary d ++ literal (root q) k d))

def code (p : Tree) := body p ++ literal (root p) 0 (reach p)

private theorem readLit {u v : Nat → Bool} {s k : Nat} {a b : Bits}
    (h : literal u s k ++ a = literal v s k ++ b) :
    (∀ i < k, u (s+i) = v (s+i)) ∧ a = b := by
  have len : (literal u s k).length = (literal v s k).length := by simp [literal]
  obtain ⟨eq,tail⟩ := List.append_inj h len
  refine ⟨?_,tail⟩
  simpa [literal,List.map_inj_left] using eq

private theorem readBody {p q : Tree} (shape : Same p q) (hp : valid p) (hq : valid q)
    (a b : Bits) (h : body p ++ a = body q ++ b) :
    reach p = reach q ∧ a = b ∧
      (agree (root p) (root q) (reach p) → output p = output q) := by
  induction shape generalizing a b with
  | @vertex j u v =>
    refine ⟨rfl,by simpa [body] using h,?_⟩
    intro ok
    simp only [output,literal,List.cons.injEq,and_true]
    apply List.map_congr_left
    intro i hi
    simpa [root] using ok i (List.mem_range.mp hi)
  | @join p q x y s t _ _ ih ij =>
    simp only [valid] at hp hq
    simp only [body,List.append_assoc] at h
    obtain ⟨ep,h,op⟩ := ih hp.1 hq.1 _ _ h
    obtain ⟨eq,h,oq⟩ := ij hp.2.1 hq.2.1 _ _ h
    obtain ⟨ed,h⟩ := unary_read _ _ _ _ h
    have ek : min (reach q) s = min (reach y) t := by omega
    rw [ed,ek] at h
    obtain ⟨digits,tail⟩ := readLit h
    refine ⟨by simp [reach,ep,ek],tail,?_⟩
    intro ok
    simp only [root,reach] at ok
    simp only [output]
    rw [op (fun i hi => ok i (by omega)), oq]
    intro i hi
    by_cases small : i < min (reach q) s
    · exact (hp.2.2 i (by omega)).symm.trans
        ((ok i (by omega)).trans (hq.2.2 i (by omega)))
    · have v := digits (i - min (reach y) t) (by omega)
      rwa [Nat.add_sub_of_le (by omega : min (reach y) t ≤ i)] at v

theorem decode {p q : Tree} (shape : Same p q) (hp : valid p) (hq : valid q)
    (a b : Bits) (h : code p ++ a = code q ++ b) :
    output p = output q ∧ a = b := by
  simp only [code,List.append_assoc] at h
  obtain ⟨e,h,f⟩ := readBody shape hp hq _ _ h
  rw [← e] at h
  obtain ⟨d,t⟩ := readLit h
  exact ⟨f (by simpa [agree] using d),t⟩

/-- At bit d a live edge connects the root components. A cut edge
closes the child's component if it contains a request. -/
def active (d : Nat) : Tree → Bool
  | vertex j _ => decide (d < j)
  | join p q s => active d p || (decide (d < s) && active d q)

def closed (d : Nat) : Tree → Nat
  | vertex _ _ => 0
  | join p q s => closed d p + closed d q + if s ≤ d ∧ active d q then 1 else 0

theorem reaches (d : Nat) (p : Tree) : active d p = true ↔ d < reach p := by
  induction p with
  | vertex => simp [active,reach]
  | join p q s ih ij => simp [active,reach,ih,ij]; omega

def edges : Tree → Nat
  | vertex _ _ => 0
  | join p q _ => edges p + edges q + 1

def loss (h : Nat) : Tree → Nat
  | vertex _ _ => 0
  | join p q s => loss h p + loss h q + (min h (reach q) - s)

theorem layer (h : Nat) (p : Tree) : loss (h+1) p = loss h p + closed h p := by
  induction p with
  | vertex => rfl
  | join p q s ih ij =>
    simp only [loss,closed,ih,ij,reaches]
    split <;> omega

def fits (h : Nat) : Tree → Prop
  | vertex j _ => j ≤ h
  | join p q _ => fits h p ∧ fits h q

theorem size {h : Nat} {p : Tree} (ok : fits h p) :
    reach p ≤ h ∧ (body p).length = edges p + 2 * loss h p := by
  have u (k : Nat) : (unary k).length = k+1 := by
    induction k <;> simp [unary, *]
  induction p with
  | vertex => exact ⟨ok,rfl⟩
  | join p q s ih ij =>
    obtain ⟨a,b⟩ := ih ok.1
    obtain ⟨c,e⟩ := ij ok.2
    simp only [reach,body,edges,loss,List.length_append,u,literal,List.length_map,
      List.length_range,b,e]
    omega

theorem budget {h : Nat} {p : Tree} (ok : fits h p) :
    (code p).length ≤ edges p + 2 * ((List.range h).map
      (fun d => closed d p + if active d p then 1 else 0)).sum := by
  have bill (k : Nat) : ((List.range k).map
      (fun d => closed d p + if active d p then 1 else 0)).sum =
      loss k p + min k (reach p) := by
    induction k with
    | zero =>
      have z (t : Tree) : loss 0 t = 0 := by induction t <;> simp [loss, *]
      simp [z]
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,layer]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,reaches]
      split <;> omega
  obtain ⟨a,b⟩ := size ok
  simp only [code,List.length_append,literal,List.length_map,List.length_range,bill]
  omega

end LinearMatroid.RelayForest
