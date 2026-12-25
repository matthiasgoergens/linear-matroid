import LinearMatroid.TerminalPartition

namespace LinearMatroid.Runnable.TerminalPartition
open ClientIndex
variable {E anchors : List Nat} {w : Nat → Nat} {lt : Nat → Nat → Bool}

def bucket (w : Nat → Nat) (anchors E : List Nat) (x : Nat) :=
  (E.filter fun y => anchorRank w anchors x == anchorRank w anchors y).length

def collisions (w : Nat → Nat) (anchors E : List Nat) :=
  (E.map (bucket w anchors E)).sum

def sortCost (lt : Nat → Nat → Bool) (out : Endpoints) :=
  (out.map (fun t => (sortM t.2.length t.2).cost lt)).sum

private theorem injective {a b h : Nat} (ha : a < 2^h) (hb : b < 2^h)
    (eq : wordBits a h = wordBits b h) : a = b := by
  induction h generalizing a b with
  | zero => simp at ha hb; omega
  | succ h ih =>
    rw [Nat.pow_succ] at ha hb
    simp only [wordBits] at eq
    split at eq <;> split at eq <;> simp only [List.cons.injEq] at eq
    · have := ih (a := a-2^h) (b := b-2^h) (by omega) (by omega) eq.2
      omega
    · cases eq.1
    · cases eq.1
    exact ih (by omega) (by omega) eq.2

private theorem height (k m : Nat) : m ≤ 2^(k + m/2^k) := by
  have h := Nat.mul_le_mul_left (2^k) (Nat.lt_two_pow_self (n := m/2^k))
  rw [Nat.mul_succ] at h
  have := Nat.div_add_mod m (2^k)
  have := Nat.mod_lt m (Nat.two_pow_pos k)
  rw [Nat.pow_add]
  omega

private theorem sum_lower (f : Nat → Nat) (a : Nat) (L : List Nat)
    (h : ∀ x ∈ L, a ≤ f x) : a * L.length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add hx (ih tail)

private theorem permSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega

private theorem cost (ord : ∀ x y, lt x y = decide (w x < w y))
    {k : Nat} (large : heightOf anchors.length ≤ 2^k) (out : Endpoints)
    (sub : (out.map Prod.snd).flatten ⊆ E)
    (good : ∀ t ∈ out, t.2.length ≤ heightOf anchors.length ∨
      ∀ x ∈ t.2, ∀ y ∈ t.2, anchorRank w anchors x = anchorRank w anchors y)
    (uniq : (out.map Prod.snd).flatten.Nodup) :
    2^k * sortCost lt out ≤ 2^k*k*(out.map Prod.snd).flatten.length +
      ((out.map Prod.snd).flatten.map (bucket w anchors E)).sum := by
  induction out with
  | nil => simp [sortCost]
  | cons t ts ih =>
    simp only [List.map_cons,List.flatten_cons] at sub uniq ⊢
    obtain ⟨hn,tn,_⟩ := List.nodup_append.mp uniq
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    have rest := ih (fun _ h => sub (List.mem_append.mpr (.inr h))) tail tn
    let L := t.2
    have first : 2^k * (sortM L.length L).cost lt ≤ 2^k*k*L.length +
        (L.map (bucket w anchors E)).sum := by
      rcases head with small | same
      · have h := (sort_spec w lt ord L.length k L (Nat.le_refl _) (Nat.le_trans small large)).2.2
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)
      have pairs := sum_lower (bucket w anchors E) L.length L (by
        intro x hx
        apply hn.length_le_of_subset
        intro y hy
        exact List.mem_filter.mpr ⟨sub (List.mem_append.mpr (.inl hy)),
          beq_iff_eq.mpr (same x hx y hy)⟩)
      have h := (sort_spec w lt ord L.length _ L (Nat.le_refl _) (height k L.length)).2.2
      apply Nat.le_trans (Nat.mul_le_mul_left _ h)
      rw [← Nat.mul_assoc,Nat.mul_add,Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.mul_div_le L.length (2^k))) pairs) _
    unfold sortCost at rest ⊢
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_append,Nat.mul_add,
      List.map_append,List.sum_append]
    unfold L at first
    omega

/-- Deterministic conditional cost for any anchor set. Collisions count
ordered equal-rank pairs, including the diagonal. -/
theorem terminal_cost (r : List Nat → Nat) (nd : E.Nodup)
    (ord : ∀ x y, lt x y = decide (w x < w y))
    (sorted : anchors.Pairwise (fun a b => w a < w b))
    {k : Nat} (large : heightOf anchors.length ≤ 2^k) :
    2^k * sortCost lt (terminals r E anchors lt) ≤
      2^k*k*E.length + collisions w anchors E := by
  obtain ⟨perm,groups⟩ := terminal_spec r E anchors nd w lt ord sorted
  have h := cost ord large (terminals r E anchors lt) perm.subset (by
    intro t ht
    rcases groups t ht with small | same
    · exact .inl small
    exact .inr (fun x hx y hy => injective (anchorRank_lt w anchors x)
      (anchorRank_lt w anchors y) (same x hx y hy))) (perm.symm.nodup nd)
  rw [perm.length_eq,permSum (perm.map (bucket w anchors E))] at h
  exact h

end LinearMatroid.Runnable.TerminalPartition
