import LinearMatroid.TwoPathCore

/-! A label is tracked by the jumps at its key in two cumulative
threshold histograms. These jumps also determine its status when
all incoming elements lie below, or above, the local keys. -/
namespace LinearMatroid.Two.PathProof
open Offline TwoEndpoints

def labels (u : Path) : IDs := u.flatMap Prod.fst

theorem snoc {P : Path → Prop} (base : P [])
    (more : ∀ (u : Path) (xs : IDs) (k j : Nat), P u → P (u ++ [(xs,k,j)])) :
    ∀ u, P u := by
  intro u
  rw [← List.reverse_reverse u]
  generalize u.reverse = v
  induction v with
  | nil => exact base
  | cons b v ih =>
    rcases b with ⟨xs,k,j⟩
    rw [List.reverse_cons]
    exact more _ xs k j ih

theorem labels_step (u : Path) (xs : IDs) (k j : Nat) :
    labels (u ++ [(xs,k,j)]) = labels u ++ xs := by simp [labels]

def c (u : Path) (s q : Nat) (f : Test) := pathEval f u ⟨s,0,q,0⟩

theorem c_step (u : Path) (xs : IDs) (k j s q : Nat) (f : Test) :
    c (u ++ [(xs,k,j)]) s q f = act (c u s q f) xs.length (xs.countP f) k j := by
  simp [c,pathEval]

theorem c_agree (s q : Nat) (f g : Test) (u : Path)
    (h : ∀ x ∈ labels u, f x = g x) : c u s q f = c u s q g := by
  induction u using snoc with
  | base => rfl
  | more u xs k j ih =>
    rw [labels_step, List.forall_mem_append] at h
    have e : xs.countP f = xs.countP g :=
      List.countP_congr (fun x hx => by rw [h.2 x hx])
    rw [c_step,c_step,ih h.1,e]

theorem c_size (u : Path) (s q r : Nat) (f g : Test) :
    (c u s q f).size = (c u s r g).size := by
  induction u using snoc with
  | base => rfl
  | more u xs k j ih => simp only [c_step,act,ih]

theorem c_mono {q r : Nat} (hr : q ≤ r) (s : Nat) (f : Test) (u : Path) :
    (c u s q f).live ≤ (c u s r f).live ∧
    (c u s q f).rejected ≤ (c u s r f).rejected := by
  induction u using snoc with
  | base => exact ⟨hr,Nat.le_refl 0⟩
  | more u xs k j ih =>
    have := c_size u s q r f f
    simp only [c_step,act]
    omega

theorem count_mono (xs : IDs) (w : Weight) {i j : Nat} (h : i ≤ j) :
    xs.countP (cheap w i) ≤ xs.countP (cheap w j) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.countP_cons,cheap,decide_eq_true_eq] at *
    split <;> split <;> omega

theorem cheap_mono (w : Weight) (s q : Nat) (u : Path) {i j : Nat} (h : i ≤ j) :
    (c u s q (cheap w i)).live ≤ (c u s q (cheap w j)).live := by
  induction u using snoc with
  | base => exact Nat.le_refl _
  | more u xs k l ih =>
    have := c_size u s q q (cheap w i) (cheap w j)
    have := count_mono xs w h
    simp only [c_step,act]
    omega

theorem count_jump (xs : IDs) (nd : xs.Nodup) (w : Weight) (inj : injective w) (x : Nat) :
    xs.countP (cheap w (w x+1)) =
    xs.countP (cheap w (w x)) + (if x ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ne, d⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons,ih d]
    by_cases e : x = y
    · subst x; simp [cheap,ne]
    have n : w x ≠ w y := fun h => e (inj _ _ h)
    simp only [cheap,decide_eq_true_eq,List.mem_cons,e,false_or]
    split <;> split <;> split <;> omega

def before (u : Path) (s q : Nat) (w : Weight) (x : Nat) :=
  c u s q (cheap w (w x))

def after (u : Path) (s q : Nat) (w : Weight) (x : Nat) :=
  c u s q (cheap w (w x + 1))

structure Jump (a b : Counts) (e : Nat) : Prop where
  r : a.rejected ≤ b.rejected
  h : a.live ≤ b.live
  l : a.accepted ≤ b.accepted
  mass : total b = total a + e

private theorem jump_act {a b : Counts} {n t t' k j e : Nat} (eq : a.size = b.size)
    (h : Jump a b e) (le : t ≤ t') :
    Jump (act a n t k j) (act b n t' k j) (e + (t'-t)) := by
  obtain ⟨_,_,_,_⟩ := h
  constructor <;> simp only [act,total] at * <;> omega

theorem jump (u : Path) (s q : Nat) (w : Weight) (x : Nat) (inj : injective w)
    (nd : (labels u).Nodup) :
    Jump (before u s q w x) (after u s q w x) (if x ∈ labels u then 1 else 0) := by
  induction u using snoc with
  | base =>
    simp only [labels,List.flatMap_nil,List.not_mem_nil,ite_false]
    exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl⟩
  | more u xs k j ih =>
    rw [labels_step] at nd ⊢
    obtain ⟨d,r,h⟩ := List.nodup_append.mp nd
    have v := count_jump xs r w inj x
    have e : (if x ∈ labels u ++ xs then 1 else 0) =
        (if x ∈ labels u then 1 else 0) +
          (xs.countP (cheap w (w x+1)) - xs.countP (cheap w (w x))) := by
      by_cases m : x ∈ labels u
      · simp [m,show x ∉ xs from fun hx => h x m x hx rfl,v]
      · simp [m,v]
    unfold before after
    rw [c_step,c_step,e]
    exact jump_act (c_size ..) (ih d) (by omega)

def R (u : Path) (s q : Nat) (w : Weight) (x : Nat) :=
  (before u s q w x).rejected < (after u s q w x).rejected

def A (u : Path) (s q : Nat) (w : Weight) (x : Nat) :=
  (before u s q w x).accepted < (after u s q w x).accepted

def idx (u : Path) (xs : IDs) (s q : Nat) (w : Weight) (x : Nat) :=
  (before u s q w x).live + xs.countP (cheap w (w x))

def cap (u : Path) (xs : IDs) (k j s : Nat) :=
  (c u s 0 all).size + xs.length - k - j

private theorem jumps_update {a b : Counts} {n t t' k j e : Nat}
    (eq : a.size = b.size) (h : Jump a b e)
    (le : t ≤ t') (one : e + (t'-t) = 1) :
    ((act a n t k j).rejected < (act b n t' k j).rejected ↔
      a.rejected < b.rejected ∨ (¬a.accepted < b.accepted ∧ a.live + t < k)) ∧
    ((act a n t k j).accepted < (act b n t' k j).accepted ↔
      a.accepted < b.accepted ∨ (¬a.rejected < b.rejected ∧ k+(a.size+n-k-j) ≤ a.live+t)) := by
  obtain ⟨_,_,_,_⟩ := h
  simp only [act,total] at *
  omega

theorem update (u : Path) (xs : IDs) (k j s q : Nat) (w : Weight) (x : Nat)
    (inj : injective w) (nd : (labels u ++ xs).Nodup) (mem : x ∈ labels u ++ xs) :
    (R (u ++ [(xs,k,j)]) s q w x ↔ R u s q w x ∨
      (¬ A u s q w x ∧ idx u xs s q w x < k)) ∧
    (A (u ++ [(xs,k,j)]) s q w x ↔ A u s q w x ∨
      (¬ R u s q w x ∧ k + cap u xs k j s ≤ idx u xs s q w x)) := by
  obtain ⟨d,r,h⟩ := List.nodup_append.mp nd
  have v := count_jump xs r w inj x
  have one : (if x ∈ labels u then 1 else 0) +
      (xs.countP (cheap w (w x+1)) - xs.countP (cheap w (w x))) = 1 := by
    by_cases m : x ∈ labels u
    · simp [m,show x ∉ xs from fun hx => h x m x hx rfl,v]
    · have hx := (List.mem_append.mp mem).resolve_left m
      simp [m,hx,v]
  simp only [R,A,idx,before,after,c_step,cap,← c_size u s q 0 (cheap w (w x)) all]
  exact jumps_update (c_size ..) (jump u s q w x inj d) (by omega) one

end LinearMatroid.Two.PathProof
