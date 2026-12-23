import LinearMatroid.Mask
namespace LinearMatroid.Sparse
open Residual

/-- The scalar pivot test on a raw word. -/
def rankAt (s : Word) (w : Nat → Nat) (t : Nat) (kept : Bool) :=
  let f := below t ∘ w
  let n := run f s 0
  if kept then n else (keys s).countP f - n

theorem exact_rank (s : Word) (w : Nat → Nat) (t : Nat) (kept : Bool) :
    let a := Sync.run [] (Sync.asOps w s)
    rankAt s w t kept = Sync.low t (if kept then a.live else a.deleted) := by
  have total (r : Word) (c : Sync.Contents) :
      Sync.low t ((Sync.asOps w r).foldl Sync.step c).live +
      Sync.low t ((Sync.asOps w r).foldl Sync.step c).deleted =
      Sync.low t c.live + Sync.low t c.deleted + (keys r).countP (below t ∘ w) := by
    induction r generalizing c with
    | nil => simp [Sync.asOps]
    | cons o r ih =>
      cases o with
      | some x =>
        specialize ih (Sync.step c (.ins (w x)))
        simp only [Sync.asOps,List.map_cons,List.foldl_cons,keys_insert,Sync.step,Sync.low_cons,
          List.countP_cons,Function.comp_apply,below,decide_eq_true_eq] at *
        omega
      | none =>
        specialize ih (Sync.step c .pop)
        simp only [Sync.asOps,List.map_cons,List.foldl_cons,keys_pop,Sync.step,Sync.low_app] at *
        have := Sync.low_cut c.live 1 t
        omega
  have h := total s ⟨[],[]⟩
  cases kept <;> simp only [rankAt,raw_low,Sync.run,Sync.low_nil, Bool.false_eq_true,
    ite_false,ite_true] at * <;> omega

/-- The pivot is selected precisely when its jump contains the desired
rank. The returned rank belongs to an actual output occurrence. -/
theorem pivot_hit (s : Word) (w : Nat → Nat) (t j : Nat) (kept : Bool)
    (a : rankAt s w t kept < j) (b : j ≤ rankAt s w (t+1) kept) :
    let q := Sync.run [] (Sync.asOps w s)
    t ∈ (if kept then q.live else q.deleted) := by
  rw [exact_rank] at a b
  dsimp only at *
  rw [Sync.low_succ] at b
  rw [←List.count_pos_iff]
  omega

theorem round (q p a f : Nat) (h : 16*p ≤ q) :
    16*(p-(a+15)/16) ≤ q-a ∧
    16*(p-(a+15)/16+f/16) ≤ q-a+f := by omega

/-- Disjoint windows starting at ascending ranks 16,32,... of F, or
at d,d-16,... of D. The chosen windows lose ≤3 entries per side. -/
theorem windows {i j u v : Nat} (h : i < j) (hu : u < 4) (hv : v < 4) :
    16*i+u < 16*j+v ∧ 16*i+v < 16*j+u := by omega

theorem shrink {n r b m z c : Nat} (big : 512 < n) (high : n ≤ 2*r)
    (blocks : b = (n+511)/512) (sample : 16*m ≤ n + 15*b)
    (rank : r ≤ 16*z + 15*b) (lift : 4*z ≤ c+6*b) (fits : c ≤ n) :
    64*(m+(n-c)) ≤ 63*n := by
  have : 256*b ≤ n := by omega
  omega

end LinearMatroid.Sparse
