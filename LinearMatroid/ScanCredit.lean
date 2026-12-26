import LinearMatroid.ConflictScan
import LinearMatroid.TwoHop

/-! Exact minimum extra rank for a chain of loss tests. -/
namespace LinearMatroid.ScanCredit
open Freeze DotLayers HiddenHierarchy
variable {α : Type} (M : Rank α)

/-- Each pair is the set before a test and the tested label. -/
inductive Chain : Mask α → List (Mask α × α) → Prop
  | nil {S} : Chain S []
  | cons {S T l x} (sub : Sub S T) (tail : Chain (add x T) l) :
      Chain S ((T,x)::l)

def cost : List (Mask α × α) → Nat
  | [] => 0
  | (T,x)::l => (M.r (add x T) - M.r T) + cost l

def kills (C : Mask α) (l : List (Mask α × α)) :=
  ∀ a ∈ l, M.r (add a.2 (join a.1 C)) ≤ M.r (join a.1 C)

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

theorem lower {S : Mask α} {l : List (Mask α × α)} (h : Chain S l)
    (C : Mask α) (k : kills M C l) : cost M l ≤ gap M C S := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons S T l x st _ ih =>
    have rest := ih (fun a ha => k a (by simp [ha]))
    have flat := k (T,x) (by simp)
    have before := anti (M := M) xs full C st
    have up := mono M xs full (show Sub (add x T) (join (add x T) C) from fun _ => Or.inl)
    have := M.step x T
    simp only [cost, gap, show join (add x T) C = add x (join T C) by
      funext z; simp [add,join,or_assoc]] at *
    omega

theorem optimum {S : Mask α} {l : List (Mask α × α)} (h : Chain S l) :
    ∃ C, kills M C l ∧ gap M C S = cost M l := by
  let C : Mask α := fun x => ∃ T, (T,x) ∈ l ∧ M.r T < M.r (add x T)
  have k : kills M C l := by
    rintro ⟨T,x⟩ mem
    by_cases inc : M.r T < M.r (add x T)
    · have cx : C x := ⟨T,mem,inc⟩
      exact mono M xs full (by
        intro z hz; rcases hz with rfl|a
        · exact Or.inr cx
        · exact a)
    exact Nat.le_of_not_gt fun u => inc (Rank.smaller (fun _ => Or.inl) u)
  refine ⟨C,k,Nat.le_antisymm ?_ (lower M xs full h C k)⟩
  suffices ∀ t : List (Mask α × α), gap M
      (fun x => ∃ T, (T,x) ∈ t ∧ M.r T < M.r (add x T)) S ≤ cost M t from this l
  intro t
  induction t with
  | nil =>
    simp only [gap,List.not_mem_nil,false_and,exists_false,cost]
    rw [show join S (fun _ => False) = S by funext a; simp [join]]
    omega
  | cons a t ih =>
    obtain ⟨T,x⟩ := a
    let D : Mask α := fun z => ∃ R, (R,z) ∈ t ∧ M.r R < M.r (add z R)
    let E : Mask α := fun z => ∃ R, (R,z) ∈ (T,x)::t ∧ M.r R < M.r (add z R)
    change gap M D S ≤ cost M t at ih
    change gap M E S ≤ M.r (add x T) - M.r T + cost M t
    by_cases inc : M.r T < M.r (add x T)
    · have eq : join S E = add x (join S D) := by
        funext z; simp only [join,E,D,List.mem_cons,Prod.mk.injEq,add]; grind
      have := M.step x (join S D)
      unfold gap at *
      rw [eq]
      omega
    · have eq : E = D := by
        funext z; simp only [E,D,List.mem_cons,Prod.mk.injEq]; grind
      rw [eq]; omega

def lift (Z : Mask α) (l : List (Mask α × α)) :=
  l.map fun a => (join a.1 Z,a.2)

omit xs full in
theorem lifted (Z : Mask α) {S l} (h : Chain S l) : Chain (join S Z) (lift Z l) := by
  induction h with
  | nil => exact .nil
  | @cons S T l x st _ ih =>
    rw [show join (add x T) Z = add x (join T Z) by funext a; simp [add,join,or_assoc]] at ih
    exact .cons (fun z hz => hz.imp_left (st z)) ih

theorem budget (Z U : Mask α) {S l} (h : Chain S l) (su : Sub S U)
    (inside : ∀ a ∈ l, Sub (add a.2 a.1) U)
    (gain : ∀ a ∈ l, M.r a.1 < M.r (add a.2 a.1)) :
    l.length + gap M Z U ≤ gap M Z S + cost M (lift Z l) := by
  induction h with
  | nil => simpa [lift,cost] using anti (M := M) xs full Z su
  | @cons S T l x st _ ih =>
    have a := ih (inside (T,x) (by simp)) (fun b hb => inside b (by simp [hb]))
      (fun b hb => gain b (by simp [hb]))
    have b := anti (M := M) xs full Z st
    have c := gain (T,x) (by simp)
    have d := mono M xs full (show Sub (add x T) (join (add x T) Z) from fun _ => Or.inl)
    have := M.step x (join T Z)
    simp only [List.length_cons,lift,List.map_cons,cost,gap,
      show join (add x T) Z = add x (join T Z) by funext z; simp [add,join,or_assoc]] at *
    omega

omit xs full in
theorem credit (s n w tests paid extra : Nat)
    (retained : s ≤ tests + w) (bill : tests ≤ w + paid + extra)
    (cover : paid ≤ n) : s ≤ n + 2*w + extra := by omega

/-- Restricted paths follow loss supports while staying outside a paid prefix. -/
inductive Escape (D T : Mask α) (L : α → Mask α) : α → α → Prop
  | stop {x} (outside : ¬T x) (last : ¬D x) : Escape D T L x x
  | step {x z y} (outside : ¬T x) (src : D x) (edge : L x z)
      (tail : Escape D T L z y) : Escape D T L x y

theorem escape (D T : Mask α) (L : α → Mask α) (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (x : α) (inc : M.r T < M.r (add x T)) :
    ∃ y, Escape D T L x y ∧ M.r T < M.r (add y T) := by
  have aux (a : α) (h : M.r T < M.r (add a T)) : ¬T a := by
    intro ha
    rw [show add a T = T by funext z; simp only [add]; grind] at h
    omega
  suffices ∀ n a, q a < n → M.r T < M.r (add a T) →
      ∃ y, Escape D T L a y ∧ M.r T < M.r (add y T) from this _ x (Nat.lt_succ_self _) inc
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a lt h
    by_cases da : D a
    · have out : ∃ z, L a z ∧ M.r T < M.r (add z T) := by
        apply Classical.byContradiction
        intro no
        have flat : M.r (join T (L a)) = M.r T := by
          exact TwoHop.absorb M xs full T (L a) fun z hz =>
            Nat.le_of_not_gt fun hz' => no ⟨z,hz,hz'⟩
        have up := mono M xs full (A := add a T) (B := add a (join T (L a)))
          (fun _ e => e.imp_right Or.inl)
        exact Nat.not_lt_of_ge (loss a da) (Rank.smaller (B := join T (L a))
          (fun _ => Or.inr) (by omega))
      obtain ⟨z,lz,hz⟩ := out
      have := early a da z lz
      obtain ⟨y,path,hy⟩ := ih z (by omega) hz
      exact ⟨y,.step (aux a h) da lz path,hy⟩
    exact ⟨a,.stop (aux a h) da,h⟩

end LinearMatroid.ScanCredit
