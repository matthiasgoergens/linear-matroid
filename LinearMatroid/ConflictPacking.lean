import LinearMatroid.ExchangeCuts

namespace LinearMatroid.ConflictPacking

def limit : Nat → Nat
  | 0 => 0
  | t+1 => limit t + limit ((t+1)/2) + 1
termination_by t => t
decreasing_by all_goals omega

variable {α : Type}
/-- A list in topological order, without repeated vertices. -/
def Ordered (e : α → α → Prop) (l : List α) :=
  l.Pairwise fun x y => x ≠ y ∧ ¬ e y x

def Cap (e : α → α → Prop) (l : List α) (t : Nat) :=
  ∀ a : List α, a ⊆ l → Ordered e a → a.length ≤ t

theorem graph (e : α → α → Prop)
    (digon : ∀ x y, e x y → e y x → False)
    (triangle : ∀ x y z, e x y → e y z → e z x → False)
    (t : Nat) (l : List α) (nd : l.Nodup) (cap : Cap e l t) :
    l.length ≤ limit t := by
  classical
  induction t using Nat.strongRecOn generalizing l with
  | ind t ih =>
    cases l with
    | nil => simp
    | cons v xs =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      have pos := cap [v] (by simp) (by simp [Ordered])
      simp only [List.length_cons,List.length_nil] at pos
      cases t with
      | zero => omega
      | succ t =>
        let i := fun x => decide (e x v)
        let o := fun x => decide (e v x)
        have sub (p : α → Bool) : xs.filter p ⊆ xs := List.filter_sublist.subset
        have small : Cap e (xs.filter i) ((t+1)/2) ∨ Cap e (xs.filter o) ((t+1)/2) := by
          apply Classical.byContradiction
          intro h
          have witness (p : α → Bool) (bad : ¬ Cap e (xs.filter p) ((t+1)/2)) :
              ∃ a, a ⊆ xs.filter p ∧ Ordered e a ∧ (t+1)/2 < a.length := by
            apply Classical.byContradiction
            exact fun no => bad (fun a sa oa =>
              Nat.le_of_not_lt fun lt => no ⟨a,sa,oa,lt⟩)
          obtain ⟨a,sa,oa,la⟩ := witness i (fun z => h (.inl z))
          obtain ⟨b,sb,ob,lb⟩ := witness o (fun z => h (.inr z))
          have big := cap (a ++ b) (by
            intro x hx
            exact List.mem_cons_of_mem _ ((List.mem_append.mp hx).elim
              (fun m => sub i (sa m)) (fun m => sub o (sb m)))) (by
            apply List.pairwise_append.mpr
            refine ⟨oa,ob,?_⟩
            intro x hx y hy
            have vi : e x v := of_decide_eq_true (List.mem_filter.mp (sa hx)).2
            have vo : e v y := of_decide_eq_true (List.mem_filter.mp (sb hy)).2
            exact ⟨fun eq => digon x v vi (eq ▸ vo), triangle x v y vi vo⟩)
          rw [List.length_append] at big
          omega
        obtain ⟨p,sp,side⟩ : ∃ p : α → Bool, Cap e (xs.filter p) ((t+1)/2) ∧
            (p = i ∨ p = o) := small.elim
              (fun a => ⟨i,a,.inl rfl⟩) (fun a => ⟨o,a,.inr rfl⟩)
        let q := fun x => !p x
        have other : Cap e (xs.filter q) t := by
          intro a sa oa
          have ax (x) (hx : x ∈ a) : x ∈ xs ∧ ¬ p x = true := by
            simpa [q] using List.mem_filter.mp (sa hx)
          rcases side with rfl | rfl
          · have more := cap (v :: a)
              (by intro x; simp; grind) (by
                refine List.pairwise_cons.mpr ⟨?_,oa⟩
                intro x hx
                have := ax x hx
                simp [i] at this
                grind)
            simp at more
            omega
          · have more := cap (a ++ [v])
              (by intro x; simp; grind) (by
                apply List.pairwise_append.mpr
                refine ⟨oa,by simp,?_⟩
                intro x hx y hy
                have := ax x hx
                simp [o] at this
                simp at hy
                grind)
            simp at more
            omega
        have lo := ih _ (by omega) _ (nd.filter p) sp
        have hi := ih _ (by omega) _ (nd.filter q) other
        have len := (List.filter_append_perm p xs).length_eq
        rw [List.length_append] at len
        rw [List.length_cons,limit]
        unfold q at hi
        omega

open Runnable Runnable.ExchangeCuts

variable {r : List Nat → Nat} {C E X Y : List Nat} (law : Lawful r)
include law

/-- An unspanned element outside a basis has an unspanned exchange
partner in it. No representability is required. -/
theorem partner (b : Basis r C E X) (A : List Nat) (sub : C ⊆ A)
    (x : Nat) (xe : x ∈ E) (out : x ∉ X) (g : r A < r (x :: A)) :
    ∃ y, Exchange r C E X y x ∧ r A < r (y :: A) := by
  let p := fun y => decide (r (y :: A) ≤ r A)
  have cover := spanAll law (X.filter p) A
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have big := mono law (A := x :: A) (B := x :: (X.filter p ++ A)) (by simp)
  have sh := law.diminish x (X.filter p ++ C) (X.filter p ++ A) (by simp; grind)
  have perm := List.filter_append_perm p X
  obtain ⟨y,m,e⟩ := findExchange law b xe out _ _ perm.subset perm.symm.subset (by omega)
  exact ⟨y,e,by simpa [p] using (List.mem_filter.mp m).2⟩

omit law in
def link (r : List Nat → Nat) (C E X Y K : List Nat) (i j : Nat) :=
    ∃ y, y ∉ K ∧ Exchange r C E X i y ∧ Exchange r C E Y y j

omit law in
theorem no_first (e : α → α → Prop) (g : α → Prop) (l : List α)
    (ord : Ordered e l) (loops : ∀ x ∈ l, ¬ e x x)
    (pred : ∀ x ∈ l, g x → ∃ y ∈ l, g y ∧ e y x) :
    ∀ x ∈ l, ¬ g x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
    have no : ¬ g x := by
      intro h
      obtain ⟨y,hy,_,edge⟩ := pred x (by simp) h
      rcases List.mem_cons.mp hy with rfl|m
      · exact loops _ (by simp) edge
      · exact (before y m).2 edge
    rw [List.forall_mem_cons]
    refine ⟨no,ih rest (by grind) ?_⟩
    intro y hy gy
    obtain ⟨z,hz,gz,e⟩ := pred y (by simp [hy]) gy
    exact ⟨z, (List.mem_cons.mp hz).resolve_left (by grind), gz, e⟩

theorem rank_cap (bx : Basis r C E X) (by' : Basis r C E Y)
    (dis : ∀ x ∈ X, x ∉ Y) (K L : List Nat) (sub : L ⊆ X)
    (loops : ∀ i ∈ L, ¬ link r C E X Y K i i) :
    Cap (link r C E X Y K) L K.length := by
  intro a sa oa
  have ax := List.Subset.trans sa sub
  have nd : a.Nodup := List.Pairwise.imp (fun h => h.1) oa
  let p := fun x => a.contains x
  let D := X.filter (fun x => !p x)
  let A := D ++ (K ++ C)
  have ca : C ⊆ A := by simp [A]
  have outside (i) (h : i ∈ X) (g : r A < r (i :: A)) : i ∈ a := by
    apply Classical.byContradiction
    intro no
    have m : i ∈ A := by simp [A,D,p,no,h]
    have := law.ext (i :: A) A (by simp; grind)
    omega
  have pred (i) (h : i ∈ a) (g : r A < r (i :: A)) :
      ∃ j ∈ a, r A < r (j :: A) ∧ link r C E X Y K j i := by
    obtain ⟨y,e,gy⟩ := partner law by' A ca i (bx.1 (ax h)) (dis _ (ax h)) g
    have no : y ∉ K := by
      intro m
      have mem : y ∈ A := by simp [A,m]
      have := law.ext (y :: A) A (by simp; grind)
      omega
    obtain ⟨j,w,gj⟩ := partner law bx A ca y (by'.1 e.1) (fun t => dis y t e.1) gy
    exact ⟨j,outside j w.1 gj,gj,⟨y,no,w,e⟩⟩
  have no := no_first _ (fun x => r A < r (x :: A)) a oa (fun i hi => loops i (sa hi)) pred
  have span := spanAll law a A (fun i hi => Nat.le_of_not_lt (no i hi))
  have small := mono law (A := X ++ C) (B := a ++ A)
    (by intro z; simp [A,D,p]; grind)
  rw [bx.2.2.1,span] at small
  have h := addBound law D (K ++ C)
  have g := addBound law K C
  have perm := (List.filter_append_perm p X).length_eq
  rw [List.length_append] at perm
  have mem : a ⊆ X.filter p := by intro z; simp [p]; grind
  have := nd.length_le_of_subset mem
  unfold A D at *
  omega

/-- Remaining X labels after the deletion of the packed vertices.
A link is a two-edge path through a surviving Y label. The two
forbidden walks here have lengths four and six, with repetitions
allowed, hence they exclude two-cycles too. -/
theorem residual (bx : Basis r C E X) (by' : Basis r C E Y)
    (dis : ∀ x ∈ X, x ∉ Y) (K L : List Nat) (sub : L ⊆ X) (nd : L.Nodup)
    (two : ∀ i ∈ L, ∀ j ∈ L, link r C E X Y K i j → link r C E X Y K j i → False)
    (three : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, link r C E X Y K i j →
      link r C E X Y K j k → link r C E X Y K k i → False) :
    L.length ≤ limit K.length := by
  let e := fun i j => i ∈ L ∧ j ∈ L ∧ link r C E X Y K i j
  apply graph e _ _ _ L nd
  · intro a sa ord
    have c := rank_cap law bx by' dis K L sub (fun i h q => two i h i h q q)
    apply c a sa
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have z := List.pairwise_iff_getElem.mp ord i j hi hj lt
    exact ⟨z.1, fun h => z.2 ⟨sa (List.getElem_mem hj),sa (List.getElem_mem hi),h⟩⟩
  · exact fun i j a b => two i a.1 j b.1 a.2.2 b.2.2
  · exact fun i j k a b c => three i a.1 j b.1 k c.1 a.2.2 b.2.2 c.2.2

end LinearMatroid.ConflictPacking
