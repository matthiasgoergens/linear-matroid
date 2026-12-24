import LinearMatroid.HiddenChain

/-! A hidden record forecasts one comparison to a sorted row.
Learn its direction on all but a few rows, simultaneously for
every record and every completion of the transcript. -/
namespace LinearMatroid.ChainProbe
variable {α : Type} [DecidableEq α]

inductive Tree (β : Type) where
  | leaf (xs : List β)
  | ask (i : Nat) (l r : Tree β)

def depth : Tree α → Nat
  | .leaf _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

/-- The hidden slot p answers yes at each position i ≤ p. -/
def run (p : Nat) : Tree α → List α
  | .leaf xs => xs
  | .ask i l r => if i ≤ p then run p r else run p l

def agree (p q : Nat) : Tree α → Prop
  | .leaf _ => True
  | .ask i l r => (i ≤ p ↔ i ≤ q) ∧ (if i ≤ p then agree p q r else agree p q l)

def flip (p q i : Nat) := ¬ (i ≤ p ↔ i ≤ q)

theorem probe (f : α → Nat) (b : Nat) (xs : List α)
    (ord : xs.Pairwise (fun a c => f a ≤ f c)) :
    ∃ t : Tree α, depth t ≤ b ∧
      (∀ p, 2^b * (run p t).length ≤ xs.length) ∧
      ∀ p q, agree p q t → ∀ a, flip p q (f a) →
        xs.count a ≤ (run p t).count a := by
  induction b generalizing xs with
  | zero => exact ⟨.leaf xs,by simp [depth],by simp [run],by simp [run]⟩
  | succ b ih =>
    let l := xs.take (xs.length/2)
    have eq := List.take_append_drop (xs.length/2) xs
    change l ++ _ = xs at eq
    have hl : l.length = xs.length/2 := by simp [l]; omega
    generalize xs.drop (xs.length/2) = s at eq
    cases s with
    | nil =>
      have := congrArg List.length eq
      simp at this
      have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [e]
      exact ⟨.leaf [],by simp [depth],by simp [run],by simp [run]⟩
    | cons x r =>
      have len := congrArg List.length eq
      simp only [List.length_append,List.length_cons] at len
      rw [← eq,List.pairwise_append,List.pairwise_cons] at ord
      obtain ⟨lt,dl,sl,cl⟩ := ih l ord.1
      obtain ⟨rt,dr,sr,cr⟩ := ih r ord.2.1.2
      refine ⟨.ask (f x) lt rt,by simp [depth]; omega,?_,?_⟩
      · intro p
        rw [run,Nat.pow_succ,Nat.mul_right_comm]
        split
        · have := sr p; omega
        · have := sl p; omega
      · intro p q h a bad
        rw [agree] at h
        rw [run,← eq,List.count_append]
        unfold flip at bad
        split
        next hp =>
          have no : a ∉ l := fun m => by
            have := ord.2.2 a m x (by simp)
            have := h.1.mp hp
            omega
          have ne : x ≠ a := fun e => bad (e ▸ h.1)
          simp [List.count_eq_zero_of_not_mem no,ne]
          exact cr p q (by simpa [hp] using h.2) a bad
        next hp =>
          have no : a ∉ x::r := fun m => by
            have u : f x ≤ f a := by
              rcases List.mem_cons.mp m with e|e
              · simp [e]
              exact ord.2.1.1 a e
            have := h.1
            omega
          rw [List.count_eq_zero_of_not_mem no,Nat.add_zero]
          exact cl p q (by simpa [hp] using h.2) a bad

def copies (xs : List α) : Nat → List α
  | 0 => []
  | k+1 => xs ++ copies xs k

omit [DecidableEq α] in
theorem copies_len (xs : List α) (k : Nat) :
    (copies xs k).length = k * xs.length := by
  induction k <;> simp [copies, *,Nat.succ_mul,Nat.add_comm]

theorem copies_count (a : α) (xs : List α) (k : Nat) :
    (copies xs k).count a = k * xs.count a := by
  induction k <;> simp [copies, *,Nat.succ_mul,Nat.add_comm]

/-- Each step sorts records by a public forecast and adds copies
of the leaf reached on the real slot. d counts forecast reversals
in a second order giving the same probe answers. -/
inductive Trace (b : Nat) (a : α) : List α → Nat → Nat → List α → Prop
  | nil (xs) : Trace b a xs 0 0 xs
  | step {xs ys zs m d p q} (f : α → Nat) (t : Tree α)
      (perm : List.Perm ys xs)
      (small : 2^b * (run p t).length ≤ ys.length)
      (keep : flip p q (f a) → ys.count a ≤ (run p t).count a)
      (rest : Trace b a (xs ++ copies (run p t) (2^b)) m d zs) :
      Trace b a xs (m+1) (if decide (f a ≤ p) == decide (f a ≤ q) then d else d+1) zs

theorem budget {b m d : Nat} {a : α} {xs zs : List α}
    (tr : Trace b a xs m d zs) :
    zs.length ≤ 2^m * xs.length ∧ (2^b)^d * xs.count a ≤ zs.count a := by
  induction tr with
  | nil => simp
  | @step xs ys zs m d p q f t perm small keep rest ih =>
    obtain ⟨u,v⟩ := ih
    rw [List.length_append,copies_len] at u
    rw [List.count_append,copies_count] at v
    rw [perm.length_eq] at small
    constructor
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans u (Nat.mul_le_mul_left _ (by omega))
    · split
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) v
      next e =>
        have h := keep (by unfold flip; simpa using e)
        rw [perm.count_eq] at h
        rw [Nat.pow_succ,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ h)
          (Nat.le_add_left _ _))) v

theorem errors {b m d h : Nat} {a : α} {xs zs : List α}
    (tr : Trace b a xs m d zs) (mem : a ∈ xs) (menu : xs.length ≤ 2^h) :
    b*d ≤ m+h := by
  obtain ⟨u,v⟩ := budget tr
  apply HiddenChain.ticket
  have pos : 1 ≤ xs.count a := List.count_pos_iff.mpr mem
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (Nat.le_trans v (Nat.le_trans List.count_le_length (Nat.le_trans u (Nat.mul_le_mul_left _ menu))))

end LinearMatroid.ChainProbe

namespace LinearMatroid.ChainProbe
/-- Row positions start at one. A winning centre forecasts the first
losing partner, a losing centre the last winning partner. -/
theorem extreme (p q i j : Nat)
    (side : (p < j ∧ j ≤ i) ∨ (i ≤ j ∧ j ≤ p))
    (rev : flip p q i) : flip p q j := by
  unfold flip at *
  omega

/-- Charge the marked endpoints of a feasible inversion matching.
Each pair that meets the marked set uses a distinct bad row. -/
theorem matching {β : Type} (pairs : List β) (ends : β → Nat)
    (row : β → Nat) (bad : List Nat)
    (bound : ∀ e ∈ pairs, ends e ≤ 2)
    (hit : ∀ e ∈ pairs, 0 < ends e → row e ∈ bad)
    (disjoint : (pairs.map row).Nodup) :
    (pairs.map ends).sum ≤ 2 * bad.length := by
  let live := pairs.filter fun e => decide (0 < ends e)
  have sub : (live.map row).Sublist (pairs.map row) := List.Sublist.map _ List.filter_sublist
  have incl : live.map row ⊆ bad := by
    intro i hi
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hi
    simp only [live,List.mem_filter,decide_eq_true_eq] at h
    exact hit e h.1 h.2
  have len := List.Nodup.length_le_of_subset (disjoint.sublist sub) incl
  rw [List.length_map] at len
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 len)
  unfold live
  clear incl len sub disjoint hit
  induction pairs with
  | nil => simp
  | cons e es ih =>
    have h := bound e (by simp)
    specialize ih (fun a ha => bound a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    split <;> simp_all only [List.length_cons,decide_eq_true_eq] <;> omega
end LinearMatroid.ChainProbe
