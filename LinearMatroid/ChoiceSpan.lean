import Std

/-! Choosing a direction on a thin sample and repairing it on the full row. -/
namespace LinearMatroid.ChoiceSpan
open Classical
noncomputable section
variable {α : Type}

abbrev SetOf (α : Type) := α → Prop
def ins (x : α) (s : SetOf α) : SetOf α := fun y => y = x ∨ s y
def union (s t : SetOf α) : SetOf α := fun y => s y ∨ t y
def sub (s t : SetOf α) := ∀ x, s x → t x

/-- Redundancy under all possible continuations of a Boolean test. -/
def redundant (f : SetOf α → Prop) (s : SetOf α) (x : α) :=
  ∀ t, f (ins x (union s t)) ↔ f (union s t)

theorem mono (f : SetOf α → Prop) {s u : SetOf α} (h : sub s u) :
    sub (redundant f s) (redundant f u) := by
  intro x hx t
  have e : union s (union u t) = union u t := by
    funext y
    have := h y
    simp only [union]
    grind
  simpa only [e] using hx (union u t)

theorem repair (cl : SetOf α → SetOf α)
    (ext : ∀ s, sub s (cl s)) (inc : ∀ s t, sub s t → sub (cl s) (cl t))
    (idem : ∀ s, cl (cl s) = cl s) {s p : SetOf α} (valid : sub s p) :
    cl (union s (fun x => p x ∧ ¬cl s x)) = cl p := by
  let u := union s (fun x => p x ∧ ¬cl s x)
  have a : sub u p := fun x h => h.elim (valid x) And.left
  have b : sub p (cl u) := by
    intro x h
    by_cases g : cl s x
    · exact inc s u (fun _ m => .inl m) x g
    exact ext u x (.inr ⟨h,g⟩)
  have c := inc _ _ b
  rw [idem] at c
  exact funext fun x => propext ⟨inc u p a x,c x⟩

variable (cl : SetOf α → SetOf α)

/-- Final sample span generators, number of jumps, and outside keys
are evaluated on the same tape. -/
def scan : List α → SetOf α → List Bool → SetOf α × Nat
  | x::xs,s,true::bs =>
    if cl s x then scan xs s bs else
    let r := scan xs (ins x s) bs
    (r.1,r.2+1)
  | _::xs,s,false::bs => scan xs s bs
  | _,s,_ => (s,0)

def probes : List α → SetOf α → Nat → List Bool → Nat
  | x::xs,s,k+1,b::bs =>
    if cl s x then probes xs s (k+1) bs
    else 1 + if b then probes xs (ins x s) k bs else probes xs s (k+1) bs
  | _,_,_,_ => 0

theorem extendsScan (xs : List α) (s : SetOf α) (bs : List Bool) :
    sub s (scan cl xs s bs).1 := by
  induction xs generalizing s bs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    cases bs with
    | nil => exact fun _ h => h
    | cons b bs =>
      cases b
      · exact ih s bs
      simp only [scan]
      split
      · exact ih s bs
      exact fun _ h => ih (ins x s) bs _ (.inr h)

def misses (xs : List α) (s : SetOf α) :=
  (xs.filter fun x => decide (¬cl s x)).length

theorem escape (ext : ∀ s, sub s (cl s))
    (inc : ∀ s t, sub s t → sub (cl s) (cl t))
    (xs : List α) (s : SetOf α) (bs : List Bool) (len : bs.length = xs.length)
    (k : Nat) (small : (scan cl xs s bs).2 < k) :
    misses cl xs (scan cl xs s bs).1 ≤ probes cl xs s k bs := by
  induction xs generalizing s bs k with
  | nil => simp [misses]
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        have keep (u : SetOf α) (h : cl u x) :
            misses cl (x::xs) (scan cl xs u bs).1 = misses cl xs (scan cl xs u bs).1 := by
          have := inc _ _ (extendsScan cl xs u bs) x h
          simp [misses,this]
        by_cases h : cl s x
        · cases b <;> simp only [scan,probes,h,ite_true,keep s h] at * <;> exact ih s bs len _ small
        cases b
        · simp only [scan,probes,h,ite_false,Bool.false_eq_true] at small ⊢
          have a := ih s bs len (k+1) small
          unfold misses at *
          rw [List.filter_cons]
          split
          · rw [List.length_cons]; omega
          · omega
        · simp only [scan,probes,h,ite_false,ite_true] at small ⊢
          rw [keep _ (ext (ins x s) x (.inl rfl))]
          have a := ih (ins x s) bs len k (by omega)
          omega
/-- One head ticket and d tail tickets at each position. -/
def total (d : Nat) : Nat → (List Bool → Nat) → Nat
  | 0,f => f []
  | n+1,f => total d n (fun t => f (true::t)) + d * total d n (fun t => f (false::t))

theorem shift (d n : Nat) (f : List Bool → Nat) :
    total d n (fun t => 1 + f t) = (d+1)^n + total d n f := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih (fun t => f (true::t)),ih (fun t => f (false::t)),
        Nat.mul_add,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm _ d]
    omega

theorem probeCost (d : Nat) (xs : List α) (s : SetOf α) (k : Nat) :
    total d xs.length (probes cl xs s k) ≤ (d+1)^xs.length * (k*(d+1)) := by
  induction xs generalizing s k with
  | nil => simp [total,probes]
  | cons x xs ih =>
    rw [List.length_cons,total,Nat.pow_succ,Nat.mul_comm _ (d+1),Nat.mul_assoc]
    cases k with
    | zero =>
      have a := ih s 0
      have e (b : Bool) : (fun t => probes cl (x::xs) s 0 (b::t)) = probes cl xs s 0 := by
        funext t
        cases xs <;> cases t <;> rfl
      rw [e,e]
      simp at a
      simp [a]
    | succ k =>
      by_cases h : cl s x
      · simp only [probes,h,ite_true]
        have a := ih s (k+1)
        rw [Nat.add_mul,Nat.one_mul]
        rw [Nat.add_comm (d * _)]
        exact Nat.add_le_add a (Nat.mul_le_mul_left d a)
      simp only [probes,h,ite_false,ite_true,Bool.false_eq_true]
      rw [shift,shift]
      have a := ih (ins x s) k
      have b := Nat.mul_le_mul_left d (ih s (k+1))
      rw [Nat.add_mul d 1,Nat.one_mul,Nat.mul_add d]
      have eq (w : Nat) : w * ((k+1)*(d+1)) = w*(k*(d+1)) + d*w + w := by
        rw [Nat.succ_mul,Nat.mul_add,Nat.mul_succ w d,Nat.mul_comm w d,Nat.add_assoc]
      rw [eq] at b ⊢
      omega
end
end LinearMatroid.ChoiceSpan
