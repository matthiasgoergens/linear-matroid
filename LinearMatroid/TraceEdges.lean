import LinearMatroid.SlackCode

namespace LinearMatroid.TraceEdges
open SlackCode

def size : (n : Nat) → (Word n → Bool) → Nat
  | 0, f => if f () then 1 else 0
  | n+1, f => size n (fun x => f (false,x)) + size n (fun x => f (true,x))

def edges : (n : Nat) → (Word n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => edges n (fun x => f (false,x)) + edges n (fun x => f (true,x)) +
      size n (fun x => f (false,x) && f (true,x))

def weight : (n : Nat) → Word n → Nat
  | 0, _ => 0
  | n+1, x => weight n x.2 + (if x.1 then 1 else 0)

def Shatters (n : Nat) (f : Word n → Bool) (s : Word n) :=
  ∀ z, ∃ y, f y = true ∧ agrees n s y z

theorem count (n : Nat) (f g : Word n → Bool) :
    size n f + size n g = size n (fun x => f x || g x) + size n (fun x => f x && g x) := by
  induction n with
  | zero => simp only [size]; grind
  | succ n ih =>
    have a := ih (fun x => f (false,x)) (fun x => g (false,x))
    have b := ih (fun x => f (true,x)) (fun x => g (true,x))
    simp only [size]
    omega

theorem mono (n : Nat) (f g : Word n → Bool) (h : ∀ x, f x = true → g x = true) :
    size n f ≤ size n g := by
  induction n with
  | zero => simp only [size]; specialize h (); grind
  | succ n ih =>
    simp only [size]
    exact Nat.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

theorem shift (n : Nat) (f g : Word n → Bool) :
    edges n f + edges n g ≤ edges n (fun x => f x || g x) + edges n (fun x => f x && g x) := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    have a := ih (fun x => f (false,x)) (fun x => g (false,x))
    have b := ih (fun x => f (true,x)) (fun x => g (true,x))
    let u (x : Word n) := f (false,x) && f (true,x)
    let v (x : Word n) := g (false,x) && g (true,x)
    have c := count n u v
    have i := mono n (fun x => u x || v x)
      (fun x => (f (false,x) || g (false,x)) && (f (true,x) || g (true,x)))
      (by simp [u,v]; grind)
    have j := mono n (fun x => u x && v x)
      (fun x => (f (false,x) && g (false,x)) && (f (true,x) && g (true,x)))
      (by simp [u,v]; grind)
    simp only [edges]
    unfold u v at c i j
    omega

/-- One-inclusion bound with an offset for coordinates already retained. -/
theorem density (n : Nat) (f : Word n → Bool) (d t : Nat)
    (cap : ∀ s, Shatters n f s → weight n s + t ≤ d) :
    edges n f + t * size n f ≤ d * size n f := by
  induction n generalizing t with
  | zero =>
    simp only [size,edges]
    split
    next h =>
      have := cap () (fun _ => ⟨(),h,trivial⟩)
      simp [weight] at this
      simpa
    next => simp
  | succ n ih =>
    let a (x : Word n) := f (false,x)
    let b (x : Word n) := f (true,x)
    have i := ih (fun x => a x || b x) t (by
      intro s hs
      apply Nat.le_trans _ (cap (false,s) (by
        rintro ⟨c,z⟩
        obtain ⟨y,hy,hz⟩ := hs z
        cases Bool.or_eq_true_iff.mp hy with
        | inl h => exact ⟨(false,y),h,by simp [agrees,hz]⟩
        | inr h => exact ⟨(true,y),h,by simp [agrees,hz]⟩))
      simp [weight])
    have j := ih (fun x => a x && b x) (t+1) (by
      intro s hs
      apply Nat.le_trans _ (cap (true,s) (by
        rintro ⟨c,z⟩
        obtain ⟨y,hy,hz⟩ := hs z
        refine ⟨(c,y),?_,by simp [agrees,hz]⟩
        cases c
        · exact (Bool.and_eq_true_iff.mp hy).1
        · exact (Bool.and_eq_true_iff.mp hy).2))
      simp [weight]; omega)
    have e := shift n a b
    have h := count n a b
    change edges n a + edges n b + size n (fun x => a x && b x) +
      t * (size n a + size n b) ≤ d * (size n a + size n b)
    rw [h, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_mul,Nat.one_mul] at j
    omega

end LinearMatroid.TraceEdges
