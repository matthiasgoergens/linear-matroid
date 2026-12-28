import LinearMatroid.HiddenHierarchy

/-! Count misses of two-outsider rejection by changes of simplification nullity. -/
namespace LinearMatroid.ClassVariation
open Classical LocalOrder HiddenHierarchy
noncomputable section
variable {α : Type} (M : Rank α)

def up (A : Mask α) (x : α) := M.r A < M.r (add x A)
def fresh (A : Mask α) (x : α) (t : List α) :=
  up M A x ∧ ∀ y ∈ t, up M (add y A) x
def classes (A : Mask α) := tally (fresh M A)
def allSet (A : Mask α) (t : List α) := pool A allItems t
def defect (A : Mask α) (t : List α) :=
  classes M A t + M.r A - M.r (allSet A t)

variable {A : Mask α} {x y : α} {t : List α}

theorem comm (x y : α) (A : Mask α) : add x (add y A) = add y (add x A) := by
  funext z; simp [add,or_left_comm]

theorem cons (x : α) (t : List α) (A : Mask α) :
    allSet A (x::t) = add x (allSet A t) := by
  funext z; simp [allSet,pool,seen,allItems,add,or_left_comm]

theorem lower (A : Mask α) (t : List α) :
    M.r (allSet A t) ≤ classes M A t + M.r A := by
  induction t with
  | nil => rw [show allSet A [] = A by funext z; simp [allSet,pool,seen]]; omega
  | cons x t ih =>
    rw [cons]
    have h : up M (allSet A t) x → fresh M A x t := by
      intro p
      refine ⟨Rank.smaller (fun _ => Or.inl) p, fun y hy => Rank.smaller ?_ p⟩
      intro z hz
      rcases hz with rfl|h
      · exact .inr ⟨hy,trivial⟩
      exact .inl h
    have := M.step x (allSet A t)
    unfold up at h
    simp only [classes,tally] at *
    split <;> grind

theorem outsider (A : Mask α) (x : α) (t : List α) :
    defect M A (x::t) - defect M A t =
      if ¬ up M (allSet A t) x ∧ fresh M A x t then 1 else 0 := by
  have := lower M A t
  have h := M.step x (allSet A t)
  unfold defect up
  rw [cons]
  simp only [classes,tally] at *
  split <;> split <;> grind

theorem shrink {D : Mask α} (ad : Sub A D) (h : fresh M D x t) :
    fresh M A x t :=
  ⟨Rank.smaller ad h.1,fun y hy =>
    Rank.smaller (fun z v => v.imp_right (ad z)) (h.2 y hy)⟩

theorem monoCount {D : Mask α} (ad : Sub A D) (t : List α) :
    classes M D t ≤ classes M A t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := shrink M (x := x) (t := t) ad
    simp only [classes,tally] at *
    split <;> split <;> grind

theorem row (A : Mask α) (x : α) (t : List α) (ind : up M A x) :
    defect M (add x A) t - defect M A t =
      if ¬ up M (allSet A t) x ∧ classes M (add x A) t = classes M A t
      then 1 else 0 := by
  have := lower M A t
  have h := M.step x (allSet A t)
  have a := M.step x A
  have b := monoCount M (A := A) (D := add x A) (fun _ => Or.inr) t
  unfold up at ind
  unfold defect up
  rw [show allSet (add x A) t = add x (allSet A t) by
    funext z; simp [allSet,pool,add,or_assoc]]
  split <;> omega

theorem parallel (h : fresh M A x t) (p : ¬ up M (add y A) x) :
    fresh M A y t ∧ ¬ up M (add x A) y := by
  obtain ⟨u,v⟩ := h
  have a := M.step x A
  have b := M.step y A
  have c := M.step y (add x A)
  rw [comm] at c
  unfold up at *
  unfold fresh up
  refine ⟨⟨by omega,fun z hz => ?_⟩,?_⟩
  · specialize v z hz
    have q := M.step y (add x (add z A))
    rw [comm y x] at q
    have f : ¬ M.r (add y (add z A)) < M.r (add x (add y (add z A))) :=
      fun g => p (Rank.smaller (fun w a => a.imp_right Or.inr) g)
    omega
  rw [comm]; omega

theorem perm (A : Mask α) {s t : List α} (p : s.Perm t) :
    classes M A s = classes M A t := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have h : fresh M A x _ ↔ fresh M A x _ :=
      (show fresh M A x _ ↔ fresh M A x _ from
        and_congr_right fun _ => forall_congr' fun y => imp_congr p.mem_iff Iff.rfl)
    simp only [classes,tally] at *
    simp [h,ih]
  | swap x y t =>
    have a := parallel M (A := A) (x := x) (y := y) (t := t)
    have b := parallel M (A := A) (x := y) (y := x) (t := t)
    have eq (z w : α) : fresh M A z (w::t) ↔ fresh M A z t ∧ up M (add w A) z := by
      simp [fresh]; grind
    simp only [classes,tally,eq]
    grind
  | trans _ _ a b => exact a.trans b

theorem pairRank (A : Mask α) (y z : α) :
    classes M A [y,z] + M.r A = M.r (add y (add z A)) := by
  have a := M.step z A
  have b := M.step y (add z A)
  have c : up M (add z A) y → up M A y := Rank.smaller (fun _ => Or.inr)
  simp [classes,tally,fresh,up] at *
  grind

theorem suffix {D : Mask α} (ad : Sub A D) (s u : List α)
    (p : t.Perm (s ++ u)) (h : classes M D t = classes M A t) :
    classes M D u = classes M A u := by
  rw [perm M D p,perm M A p] at h
  clear p
  induction s with
  | nil => exact h
  | cons y s ih =>
    apply ih
    have a := shrink M (x := y) (t := s++u) ad
    have b := monoCount M ad (s++u)
    simp only [List.cons_append,classes,tally] at *
    grind

theorem noPair (ind : up M A x) :
    classes M (add x A) t = classes M A t ↔
    ∀ y ∈ t, ∀ z ∈ t, up M (add y (add z A)) x := by
  constructor
  · intro h y hy z hz
    have same : classes M (add x A) [y,z] = classes M A [y,z] := by
      by_cases e : y = z
      · subst y
        have a := suffix M (A := A) (D := add x A) (fun _ => Or.inr)
          (t.erase z) [z] ((List.perm_cons_erase hz).trans (List.perm_append_comm (l₁ := [z]))) h
        have f (S : Mask α) : classes M S [z,z] = classes M S [z] := by
          have b : ¬ up M (add z S) z := by
            unfold up
            rw [show add z (add z S) = add z S by funext a; simp [add]]
            omega
          simp [classes,tally,fresh,b]
        rwa [f,f]
      have m : z ∈ t.erase y := (List.mem_erase_of_ne (Ne.symm e)).mpr hz
      exact suffix M (A := A) (D := add x A) (fun _ => Or.inr)
        ((t.erase y).erase z) [y,z] (((List.perm_cons_erase hy).trans
          ((List.perm_cons_erase m).cons y)).trans (List.perm_append_comm (l₁ := [y,z]))) h
    have a := pairRank M (add x A) y z
    have b := pairRank M A y z
    rw [comm z x,comm y x] at a
    unfold up at *
    omega
  intro h
  induction t with
  | nil => rfl
  | cons y t ih =>
    have c : fresh M (add x A) y t ↔ fresh M A y t := by
      refine ⟨shrink M (fun _ => Or.inr),?_⟩
      intro f
      obtain ⟨a,b⟩ := f
      unfold fresh up
      unfold up at a b h
      constructor
      · have m := h y (by simp) y (by simp)
        rw [show add y (add y A) = add y A by funext z; simp [add]] at m
        rw [comm y x]
        have := M.step x A
        omega
      intro z hz
      have m := h y (by simp) z (by simp [hz])
      specialize b z hz
      rw [comm z x,comm y x]
      have := M.step x (add z A)
      omega
    specialize ih (fun z hz w hw => h z (by simp [hz]) w (by simp [hw]))
    simp only [classes,tally,c] at *
    rw [ih]

open Freeze

/-- At the cut before y, contracting the rows on the right leaves
the rank of the outsiders through y unchanged. Every pair starting
at y on the right projects to rank at most one. We need only the
pair with x. The list of outsiders is in reverse layout order. -/
def thin (A : Mask α) (t : List α) :=
  ∀ a b x y u, t = a ++ x :: (b ++ y :: u) →
    ∃ L : Mask α,
      M.r (join (allSet A (y::u)) L) + M.r A =
        M.r (join A L) + M.r (allSet A (y::u)) ∧
      M.r (add x (add y (join A L))) ≤ M.r (join A L) + 1

theorem trigger (h : up M A x) (stop : ¬ up M (allSet A t) x) :
    ∃ b y u, t = b ++ y::u ∧ up M (allSet A u) x ∧ ¬ up M (allSet A (y::u)) x := by
  induction t with
  | nil =>
    rw [show allSet A [] = A by funext z; simp [allSet,pool,seen]] at stop
    exact (stop h).elim
  | cons y t ih =>
    by_cases p : up M (allSet A t) x
    · exact ⟨[],y,t,rfl,p,stop⟩
    obtain ⟨b,z,u,e,v⟩ := ih p
    exact ⟨y::b,z,u,by simp [e],v⟩

variable (xs : List α) (full : ∀ z, z ∈ xs)
include xs full

theorem independent (thinCut : thin M A (x::t)) (h : fresh M A x t) :
    up M (allSet A t) x := by
  apply Classical.byContradiction
  intro stop
  obtain ⟨b,y,u,e,on',off⟩ := trigger M h.1 stop
  obtain ⟨L,exact',bound⟩ := thinCut [] b x y u (by simp [e])
  have yUp : up M (allSet A u) y := by
    have m := M.step y (add x (allSet A u))
    rw [comm y x] at m
    rw [cons] at off
    unfold up at *
    omega
  have yBase : up M A y := Rank.smaller (fun _ => Or.inl) yUp
  have pair := h.2 y (by simp [e])
  have sub : Sub (add x (add y A)) (add x (allSet A (y::u))) := by
    rw [cons]
    exact fun z a => a.imp_right (fun c => c.imp_right Or.inl)
  have f := dr M xs full sub L
  have g := mono M xs full (A := join (allSet A (y::u)) L)
    (B := join (add x (allSet A (y::u))) L)
    (fun z a => a.imp_left Or.inr)
  rw [show join (add x (add y A)) L = add x (add y (join A L)) by
    funext z; simp [add,join,or_assoc]] at f
  unfold up at *
  omega

theorem zero (A : Mask α) (t : List α) (h : thin M A t) :
    defect M A t = 0 := by
  induction t with
  | nil =>
    rw [defect,show allSet A [] = A by funext z; simp [allSet,pool,seen]]
    simp [classes,tally]
  | cons x t ih =>
    specialize ih (fun a b w y u e => h (x::a) b w y u (by simp [e]))
    have a := outsider M A x t
    have f := independent M xs full h
    split at a <;> grind

end
end LinearMatroid.ClassVariation
