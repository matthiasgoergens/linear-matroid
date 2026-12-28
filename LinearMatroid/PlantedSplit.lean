import Std

/-! A hidden column sampled from a code. A test touching no entry
of that column is free once all other entries have been fixed. -/
namespace LinearMatroid.PlantedSplit

variable {Q A Z : Type}

/-- A wrong digit creates exactly one improving crossing on
the two reflected copies of its row. -/
theorem reflected (h x a : Nat) (hx : x < h) (ha : a < h) :
    (if x < a then 1 else 0) + (if h-1-x < h-1-a then 1 else 0) =
      if x = a then 0 else 1 := by
  split <;> split <;> split <;> omega

inductive Tree (Q A : Type) where
  | out (a : A)
  | ask (q : Q) (l r : Tree Q A)

def run (ans : Q → Bool) : Tree Q A → A
  | .out a => a
  | .ask q l r => if ans q then run ans l else run ans r

def depth : Tree Q A → Nat
  | .out _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def toll (hit ans : Q → Bool) : Tree Q A → Nat
  | .out _ => 0
  | .ask q l r => (if hit q then 1 else 0) +
      if ans q then toll hit ans l else toll hit ans r

/-- Accept if the column is guessed or its local test budget runs out.
base supplies the replies fixed by the other columns. -/
def stop (hit base : Q → Bool) (win : A → Bool) : Tree Q A → Nat → Tree Q Bool
  | .out a, t => .out (t == 0 || win a)
  | .ask q l r, t =>
    if t == 0 then .out true
    else if hit q then .ask q (stop hit base win l (t-1)) (stop hit base win r (t-1))
    else if base q then stop hit base win l t else stop hit base win r t

theorem shallow (hit base : Q → Bool) (win : A → Bool) (T : Tree Q A) (t : Nat) :
    depth (stop hit base win T t) ≤ t := by
  induction T generalizing t with
  | out => simp [stop,depth]
  | ask q l r hl hr =>
    simp only [stop]
    split
    · simp [depth]
    · next h =>
      have pos : t ≠ 0 := by simpa using h
      split
      · simp only [depth]; have := hl (t-1); have := hr (t-1); omega
      · split
        · exact hl _
        · exact hr _

theorem stopped (hit base ans : Q → Bool) (win : A → Bool)
    (fixed : ∀ q, hit q = false → ans q = base q) (T : Tree Q A) (t : Nat) :
    run ans (stop hit base win T t) = true ↔
      t ≤ toll hit ans T ∨ win (run ans T) = true := by
  induction T generalizing t with
  | out => simp [run,stop,toll]
  | ask q l r hl hr =>
    by_cases e : t = 0
    · simp [stop,e,run]
    cases h : hit q
    · cases a : base q <;> simp [run,stop,e,h,fixed q h,a,toll,hl,hr]
    · cases a : ans q <;> simp [run,stop,e,h,a,toll,hl,hr] <;> simp [Nat.add_comm]

def cnt (zs : List Z) (p : Z → Bool) := (zs.filter p).length

/-- Compare a planted and null experiment conditional on the outside.
The statistical distance assumption is one-sided and scaled by s. -/
theorem transfer (zs : List Z) (hit base : Q → Bool) (win : A → Bool)
    (plant null : Z → Q → Bool) (t s : Nat)
    (pf : ∀ z q, hit q = false → plant z q = base q)
    (nf : ∀ z q, hit q = false → null z q = base q)
    (fool : ∀ D : Tree Q Bool, depth D ≤ t →
      s * cnt zs (fun z => run (plant z) D) ≤
      s * cnt zs (fun z => run (null z) D) + zs.length)
    (T : Tree Q A) :
    s * cnt zs (fun z => win (run (plant z) T)) ≤
    s * cnt zs (fun z => decide (t ≤ toll hit (null z) T) || win (run (null z) T)) +
      zs.length := by
  have h := fool _ (shallow hit base win T t)
  have eq (z : Z) : run (null z) (stop hit base win T t) =
      (decide (t ≤ toll hit (null z) T) || win (run (null z) T)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [stopped hit base _ win (nf z),Bool.or_eq_true,decide_eq_true_eq]
  simp only [eq] at h
  apply Nat.le_trans _ h
  apply Nat.mul_le_mul_left
  unfold cnt
  clear h fool
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have sub := (stopped hit base _ win (pf z) T t).mpr
    simp only [List.filter_cons]
    split <;> split <;> grind

variable {J : Type}

theorem tollSum (js : List J) (hit : J → Q → Bool) (ans : Q → Bool)
    (two : ∀ q, (js.map (fun j => if hit j q then 1 else 0)).sum ≤ 2)
    (T : Tree Q A) :
    (js.map fun j => toll (hit j) ans T).sum ≤ 2 * depth T := by
  induction T with
  | out =>
    simp [toll,depth]
    clear two
    induction js <;> simp_all
  | ask q l r hl hr =>
    have add (U : Tree Q A) (ks : List J) :
        (ks.map fun j => (if hit j q then 1 else 0) + toll (hit j) ans U).sum =
        (ks.map fun j => if hit j q then 1 else 0).sum +
        (ks.map fun j => toll (hit j) ans U).sum := by
      induction ks with
      | nil => simp
      | cons j ks ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    specialize two q
    cases h : ans q <;> simp only [toll,h,ite_true,Bool.false_eq_true,ite_false,add,depth] <;> omega

theorem localCount (js : List J) (hit : J → Q → Bool) (ans : Q → Bool)
    (two : ∀ q, (js.map (fun j => if hit j q then 1 else 0)).sum ≤ 2)
    (T : Tree Q A) (t : Nat) (won : J → Bool)
    (one : cnt js won ≤ 1) :
    t * cnt js (fun j => decide (t ≤ toll (hit j) ans T) || won j) ≤
      2 * depth T + t := by
  have h (ks : List J) :
      t * cnt ks (fun j => decide (t ≤ toll (hit j) ans T) || won j) ≤
      (ks.map fun j => toll (hit j) ans T).sum + t * cnt ks won := by
    induction ks with
    | nil => simp [cnt]
    | cons j ks ih =>
      unfold cnt at *
      cases a : won j <;> by_cases b : t ≤ toll (hit j) ans T <;>
        simp only [List.filter_cons,a,b,decide_true,decide_false,Bool.or_true,Bool.or_false,
          ite_true,ite_false,Bool.false_eq_true,List.length_cons,List.map_cons,List.sum_cons,
          Nat.mul_succ] <;> omega
  have := Nat.mul_le_mul_left t one
  have := tollSum js hit ans two T
  specialize h js
  omega

end LinearMatroid.PlantedSplit
