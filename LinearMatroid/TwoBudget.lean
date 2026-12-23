import LinearMatroid.TwoMeter
import LinearMatroid.TwoShape

namespace LinearMatroid.Two.Direct.Meter
open Offline Comparison

def probes (M k : Nat) := (k+1)*(M+4)
def entry (M : Nat) := 4*(M*M)+M+1
def localCost (M B : Nat) :=
  B + 4*(2*M*(2*M)) + M*M + M*probes M M + M + 2*M*(M+1) + 1
def unitCost (M B : Nat) := entry M + localCost M B
def budget (M B k : Nat) := (2*k+1)*unitCost M B

variable {M B f : Nat} {fee : Fee} {s : Tree} {le : Oracle} {w : Weight}

def Capped (fee : Fee) (M B : Nat) :=
  ∀ {t : Tree} {o : Oracle} {v : Weight}, mass t ≤ M → (ids t).Nodup →
    Represents (ids t) o v → injective v → block < n t → fee o t ≤ B

def Fits (fee : Fee) (M B f : Nat) :=
  ∀ {t : Tree} {o : Oracle} {v : Weight}, mass t ≤ M → n t ≤ f →
    (ids t).Nodup → size t = 0 → Represents (ids t) o v → injective v →
    (run fee f t o).steps ≤ budget M B (n t) ∧
    (run fee f t o).probe ≤ probes M (n t)

private theorem scan_cap (h : mass s ≤ M) : scans s ≤ M*M :=
  Nat.le_trans (scans_le h) (Nat.mul_le_mul_right _ h)

private theorem leaf_cap (le : Oracle) (h : mass s ≤ M) :
    entry M + (leaf s le).steps ≤ budget M B (n s) ∧
    (leaf s le).probe + 1 ≤ probes M (n s) := by
  have a := scan_cap h
  have b : n s ≤ M := Nat.le_trans (n_le_mass _) h
  have c : unitCost M B ≤ budget M B (n s) := Nat.le_mul_of_pos_left _ (by omega)
  have d : M+4 ≤ probes M (n s) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [leaf]
  unfold unitCost localCost at c
  omega

private theorem combine {a b k : Nat} (dec : a + b < k) :
    unitCost M B + budget M B a + budget M B b ≤ budget M B k := by
  have h := Nat.mul_le_mul_right (unitCost M B)
    (show 1 + (2*a+1) + (2*b+1) ≤ 2*k+1 by omega)
  simpa only [Nat.add_mul,Nat.one_mul,budget] using h

private theorem pass_cap (cap : Capped fee M B) (ih : Fits fee M B f)
    (h : mass s ≤ M) (len : n s ≤ f+1) (nd : (ids s).Nodup) (cl : size s = 0)
    (r : Represents (ids s) le w) (inj : injective w) (major : n s ≤ 2*rank s) :
    entry M + (pass fee (run fee f) s le).steps ≤ budget M B (n s) ∧
    (pass fee (run fee f) s le).probe + 1 ≤ probes M (n s) := by
  unfold pass
  split
  · exact leaf_cap le h
  next big =>
    have large := Nat.lt_of_not_ge big
    let p := batch le s
    obtain ⟨so,perm,costP,agree⟩ := batch_spec nd r inj (Nat.lt_of_not_ge big)
    have eq := all_eval perm agree
    have lp : n p.val = n s := perm.length_eq
    have dp : (ids p.val).Nodup := perm.nodup_iff.mpr nd
    have cp : size p.val = 0 := by rw [size,eq]; exact cl
    have orient : n p.val ≤ 2*rank p.val := by rw [lp,rank,eq]; exact major
    change 8*p.calls + 4165*cost p.val + 24998 ≤ 105*n s at costP
    obtain ⟨ct,nt,smallT,pass⟩ := Eight.pick_volume dp cp orient so
    let t := (Eight.pick p.val).1
    have sub : ids t ⊆ ids s := (Eight.pick_sub dp so).subset.trans perm.subset
    have lt : n t ≤ f := by
      change 8*n t ≤ n p.val + 7*cost p.val at smallT
      omega
    let first := (run fee f t le).answer
    have correct₁ : Right t w first := by
      unfold first
      rw [erase]
      exact loop_spec f t le w lt nt ct
        (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    let m := (Eight.pick p.val).2 first.val
    obtain ⟨safe,shrink⟩ := pass w rfl inj _ correct₁.2
    have cert : ∀ x ∈ ids s, m x = true → hit w s x := by
      intro x hx mx
      have z := safe x (perm.symm.subset hx) mx
      simpa only [hit,p,agree] using z
    obtain ⟨pr,sz,restore⟩ := prune_spec s m nd inj cert
    have residual : (ids (prune s m)).Perm ((ids p.val).filter (fun x => !m x)) :=
      pr.trans (perm.symm.filter _)
    have dec : 8*(n t + n (prune s m)) ≤ 5*n s + 119*cost p.val := by
      rw [←lp]
      unfold n
      rw [residual.length_eq]
      exact shrink
    have du := pr.nodup_iff.mpr (nd.filter _)
    have sub' : ids (prune s m) ⊆ ids s := pr.subset.trans List.filter_sublist.subset
    have ns : n s ≤ M := Nat.le_trans (n_le_mass _) h
    have ht : mass t ≤ M := Nat.le_trans (sample_mass_le nd r inj large) ns
    have hp : mass p.val ≤ 2*M := Nat.le_trans (batch_mass nd r inj large) (by omega)
    have hm := Nat.le_trans (mass_prune s m) h
    have dec' : n t + n (prune s m) < n s := by omega
    obtain ⟨as₁,ap⟩ := ih ht lt nt ct
      (fun x hx y hy => r x (sub hx) y (sub hy)) inj
    obtain ⟨bs,bp⟩ := ih hm (by omega) du (sz.trans cl)
      (fun x hx y hy => r x (sub' hx) y (sub' hy)) inj
    let z := (Eight.sampleData p.val).2 first.val
    have nz : z.length ≤ n s :=
      Nat.le_trans ((Eight.prepare_spec _ dp so).part first.val).length_le (Nat.le_of_eq lp)
    let a := run fee f t le
    let b := run fee f (prune s m) le
    change a.steps ≤ _ at as₁
    change a.probe ≤ _ at ap
    change b.steps ≤ _ at bs
    change b.probe ≤ _ at bp
    change entry M + (fee le s + 4*scans p.val + scans t + n t*a.probe +
      mass s + 2*n s*(z.length+1) + a.steps + b.steps) ≤ _ ∧
      z.length + 2 + b.probe + 1 ≤ _
    constructor
    · have pa : a.probe ≤ probes M M :=
        Nat.le_trans ap (Nat.mul_le_mul_right _ (by omega : n t+1 ≤ M+1))
      have ca := Nat.mul_le_mul (show n t ≤ M by omega) pa
      have cz := Nat.mul_le_mul (show 2*n s ≤ 2*M by omega) (show z.length+1 ≤ M+1 by omega)
      have loc : fee le s + 4*scans p.val + scans t + n t*a.probe +
          mass s + 2*n s*(z.length+1) ≤ localCost M B := by
        have := cap h nd r inj large
        have := scan_cap hp
        have := scan_cap ht
        unfold localCost
        omega
      have join := combine (M:=M) (B:=B) dec'
      unfold unitCost at join
      omega
    · have up := Nat.mul_le_mul_right (M+4) (show n (prune s m)+1 ≤ n s by omega)
      unfold probes at *
      rw [Nat.add_mul (n s),Nat.one_mul]
      omega

theorem run_cap (cap : Capped fee M B) (fuel : Nat) : Fits fee M B fuel := by
  induction fuel with
  | zero =>
    intro s le w h _ _ _ _ _
    obtain ⟨a,b⟩ := leaf_cap (B:=B) le h
    simp only [run]
    omega
  | succ f ih =>
    intro s le w h len nd cl r inj
    have sc := scan_cap h
    simp only [run]
    split
    · obtain ⟨a,b⟩ := pass_cap cap ih h len nd cl r inj (by assumption)
      unfold entry at a
      simp only
      omega
    next minor =>
      let v := invert (ids s) w
      have inv : Represents (ids (dual s)) (fun x y => le y x) v := by
        rw [ids_dual]
        exact fun x hx y hy => (r y hy x hx).trans (invert_le w hx hy).symm
      have l : n (dual s) = n s := by simp [n]
      have d := rank_dual s cl
      change rank (dual s) + rank s = n s at d
      obtain ⟨a,b⟩ := pass_cap cap ih (by rwa [mass_dual]) (by omega)
        (by simpa) (by simpa) inv (invert_inj _ inj) (by omega)
      rw [l] at a b
      unfold entry at a
      simp only
      omega

/-- Includes decoding the accepted labels and forwarding all comparator calls. -/
def total (M B : Nat) :=
  budget M B M + 2*(M*M) + M*(probes M M+1) + 35*M*(M+2)

theorem execute_cap (cap : Capped fee M B) (h : mass s ≤ M)
    (nd : (ids s).Nodup) (cl : size s = 0) (r : Represents (ids s) le w) :
    (execute fee s le).steps ≤ total M B := by
  obtain ⟨a,b⟩ := run_cap cap (n s) h (Nat.le_refl _) nd cl (tie_spec r) (Decision.strict _ _)
  have ns : n s ≤ M := Nat.le_trans (n_le_mass _) h
  have sc := scan_cap h
  have u : budget M B (n s) ≤ budget M B M :=
    Nat.mul_le_mul_right _ (by omega : 2*n s+1 ≤ 2*M+1)
  have v : probes M (n s) ≤ probes M M :=
    Nat.mul_le_mul_right _ (by omega : n s+1 ≤ M+1)
  have z : (run fee (n s) s (tie le)).answer.calls ≤ 35*n s := by
    rw [erase]
    exact (loop_correct _ nd cl (tie_spec r) (Decision.strict _ _)).1
  have q := Nat.mul_le_mul (Nat.le_trans z (Nat.mul_le_mul_left 35 ns))
    (show n s+2 ≤ M+2 by omega)
  have p := Nat.mul_le_mul ns (Nat.add_le_add_right (Nat.le_trans b v) 1)
  simp only [execute,total]
  omega

end LinearMatroid.Two.Direct.Meter
