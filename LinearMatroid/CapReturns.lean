import LinearMatroid.RecordCaps

/-! Each stream starts awake. A strict record below the current cap
puts it to sleep. A return to the original offer wakes it. -/
namespace LinearMatroid.CapReturns

structure State where
  cap : Nat
  awake : Bool
  falls : Nat
  wakes : Nat

def start (z : Nat) : State := ⟨z,true,0,0⟩

def next (z u : Nat) (s : State) : State :=
  if u < s.cap then
    ⟨u,false,s.falls + (if s.awake then 1 else 0),s.wakes⟩
  else if z ≤ u then
    ⟨s.cap,true,s.falls,s.wakes + (if s.awake then 0 else 1)⟩
  else s

def run (z : Nat) (xs : List Nat) := xs.foldl (fun s u => next z u s) (start z)

theorem append (z u : Nat) (xs : List Nat) :
    run z (xs ++ [u]) = next z u (run z xs) := by simp [run]

/-- Chronological subsequence of strict lows alternating with returns. -/
inductive Trace (z : Nat) : List Nat → Nat → Nat → Bool → Prop
  | nil : Trace z [] 0 z true
  | skip {xs k c a u} : Trace z xs k c a → Trace z (xs ++ [u]) k c a
  | low {xs k c u} : Trace z xs k c true → u < c → (∀ v ∈ xs, u < v) →
      Trace z (xs ++ [u]) k u false
  | high {xs k c u} : Trace z xs k c false → z ≤ u →
      Trace z (xs ++ [u]) (k+1) c true

def Good (z : Nat) (xs : List Nat) (s : State) : Prop :=
  s.cap ≤ z ∧ (∀ v ∈ xs, s.cap ≤ v) ∧ (∀ p, p ≤ z → (∀ u ∈ xs, p ≤ u) → p ≤ s.cap) ∧
  s.falls = s.wakes + (if s.awake then 0 else 1) ∧
  ∃ c, s.cap ≤ c ∧ Trace z xs s.wakes c s.awake

theorem invariant (z : Nat) (xs : List Nat) : Good z xs (run z xs) := by
  suffices h : ∀ ys : List Nat, Good z ys.reverse (run z ys.reverse) by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil =>
    refine ⟨Nat.le_refl _,by simp,fun _ h _ => h,rfl,z,Nat.le_refl _,Trace.nil⟩
  | cons u ys ih =>
    let xs := ys.reverse
    rw [List.reverse_cons]
    change Good z (xs ++ [u]) (run z (xs ++ [u]))
    change Good z xs (run z xs) at ih
    rw [append]
    obtain ⟨bound,old,lb,bill,c,hc,tr⟩ := ih
    have lower (p : Nat) (a : p ≤ z) (b : ∀ v ∈ xs ++ [u], p ≤ v) :
        p ≤ (run z xs).cap ∧ p ≤ u :=
      ⟨lb p a (fun v hv => b v (by simp [hv])), b u (by simp)⟩
    have prev (v : Nat) (hv : v ∈ xs ++ [u]) : (run z xs).cap ≤ v ∨ v = u := by
      simp at hv
      exact hv.imp_left (old v)
    unfold Good next
    split
    · rename_i lt
      refine ⟨by simp; omega, ?_, fun p a b => (lower p a b).2, ?_, ?_⟩
      · intro v hv; have := prev v hv; simp; omega
      · cases h : (run z xs).awake <;> simp [h] at bill ⊢ <;> omega
      · cases h : (run z xs).awake <;> rw [h] at tr
        · exact ⟨c,by simp; omega,Trace.skip tr⟩
        · exact ⟨u,Nat.le_refl _,Trace.low tr (by omega) (fun v hv => Nat.lt_of_lt_of_le lt (old v hv))⟩
    · rename_i ge
      have all : ∀ v ∈ xs ++ [u], (run z xs).cap ≤ v := by
        intro v hv; have := prev v hv; omega
      split
      · rename_i hi
        refine ⟨bound, all, fun p a b => (lower p a b).1, ?_, c, hc, ?_⟩
        · cases h : (run z xs).awake <;> simp [h] at bill ⊢ <;> omega
        · cases h : (run z xs).awake <;> rw [h] at tr <;> simp
          · exact Trace.high tr hi
          · exact Trace.skip tr
      · exact ⟨bound,all,fun p a b => (lower p a b).1,bill,c,hc,Trace.skip tr⟩

/-- If the high witness was not exhausted, the appropriate scan
has an eligible value in the interval. -/
theorem offer (z p l u k : Nat) (xs : List Nat)
    (a : l ≤ p) (b : p ≤ z) (d : z ≤ u) (e : ∀ v ∈ xs, p ≤ v)
    (live : (run z xs).wakes < k) :
    let s := run z xs
    s.falls ≤ k ∧ l ≤ (if s.awake then s.cap else z) ∧
      (if s.awake then s.cap else z) ≤ u := by
  obtain ⟨bound,_,lb,bill,_⟩ := invariant z xs
  have := lb p b e
  simp only
  cases h : (run z xs).awake <;> simp [h] at bill ⊢ <;> omega

end LinearMatroid.CapReturns
