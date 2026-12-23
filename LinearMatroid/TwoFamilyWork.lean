import LinearMatroid.TwoCompileFamily
import LinearMatroid.TwoMass

/-!
Structural cost of the two stages before solving a flat quota instance.

A step processes a list cell or tree node with bounded local computation,
including an input mask lookup, label equality, or arithmetic on a count.
Scans are charged in full even when short-circuiting. In particular,
`wrap` can scan the current list once for *each* original label, and
`compile` computes both endpoint counts from scratch at every quota.
-/
namespace LinearMatroid.TwoFamily
open Offline TwoExchange

def nodes : Tree → Nat
  | .leaf _ => 1
  | .join a b => nodes a + nodes b + 1
  | .quota _ _ a => nodes a + 1

/-- At most one extra constructor per rule, including repeated rules. -/
theorem nodes_wrap (root xs : IDs) (s : Tree) (rs : List Rule) :
    nodes (wrap root xs s rs) ≤ nodes s + rs.length := by
  induction rs with
  | nil => simp [wrap]
  | cons r rs ih =>
    simp only [wrap, List.length_cons]
    split
    · rw [nodes]; omega
    · omega

/-- Full local scans for an assembly call on m out of n labels.
For each rule, cut checks membership and performs all and two counts.
Wrapping scans the root with a nested contains and tests all on the sublist.
Charge two filters and a constructor even on a singleton. -/
def scans (n m r : Nat) :=
  1 + 2*m + r * ((2 + 3*m) + (1 + n*(1+m) + m))

private theorem scans_le {n m : Nat} (r : Nat) (h : m ≤ n) :
    scans n m r ≤ scans n n r := by
  unfold scans
  apply Nat.add_le_add (by omega)
  apply Nat.mul_le_mul_left
  have := Nat.mul_le_mul_left n (Nat.add_le_add_left h 1)
  omega

/-- Follow the exact partitions used by assemble. -/
def assemblyWork (root : IDs) (rs : List Rule) : Nat → IDs → Nat
  | 0, _ => 1
  | _+1, [] => 1
  | _+1, [_] => scans root.length 1 rs.length
  | fuel+1, x::y::ys =>
    let xs := x::y::ys
    let p := (cut xs x rs).mem
    assemblyWork root rs fuel (xs.filter p) +
      assemblyWork root rs fuel (xs.filter (fun z => !p z)) +
      scans root.length xs.length rs.length

private theorem combine_bounds {a b c u v n k : Nat}
    (ha : a + k ≤ 2*u*k) (hb : b + k ≤ 2*v*k)
    (hc : c ≤ k) (h : u + v = n) : a + b + c + k ≤ 2*n*k := by
  rw [←h, Nat.mul_add, Nat.add_mul]
  omega

/-- No laminarity or feasibility hypothesis is needed for the cost.
Distinct labels suffice to force two nonempty children at each split. -/
theorem assembly_bounds (root : IDs) (rs : List Rule) (fuel : Nat) (xs : IDs)
    (nd : xs.Nodup) (ne : xs ≠ []) (len : xs.length ≤ root.length) :
    let k := rs.length + 1
    let q := scans root.length root.length rs.length
    nodes (assemble root rs fuel xs) + k ≤ 2*xs.length*k ∧
      assemblyWork root rs fuel xs + q ≤ 2*xs.length*q := by
  induction fuel generalizing xs with
  | zero =>
    have pos := List.length_pos_iff.mpr ne
    have bound (k : Nat) (hk : 1 ≤ k) : 1 + k ≤ 2*xs.length*k := by
      have := Nat.mul_le_mul_right k (show 2 ≤ 2*xs.length by omega)
      omega
    exact ⟨bound _ (by omega), bound _ (by unfold scans; omega)⟩
  | succ fuel ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        have h := nodes_wrap root [x] (.leaf x) rs
        have s := scans_le rs.length len
        simp only [List.length_cons,List.length_nil,Nat.zero_add,nodes,assemble,assemblyWork] at h s ⊢
        omega
      | cons y ys =>
        let xs := x::y::ys
        have proper : ¬Family.Whole xs (fun z => decide (z = x)) := by
          intro h
          have hy := h y (by simp [xs])
          simp at hy
          exact (List.nodup_cons.mp nd).1 (by simp [hy])
        let p := (cut xs x rs).mem
        obtain ⟨px,pr,_,_⟩ := cut_max rs proper
        let u := xs.filter p
        let v := xs.filter (fun z => !p z)
        have hu : u ≠ [] := List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨show x ∈ xs by simp [xs], px⟩)
        have hv : v ≠ [] := by
          intro e
          apply pr
          intro z hz
          cases h : p z
          · have : z ∈ v := List.mem_filter.mpr ⟨hz,by simp [h]⟩
            rw [e] at this
            contradiction
          · exact h
        have total : u.length + v.length = xs.length := by
          simpa only [List.length_append] using (List.filter_append_perm p xs).length_eq
        change xs.length ≤ root.length at len
        obtain ⟨a,b⟩ := ih u (nd.filter _) hu (by omega)
        obtain ⟨c,d⟩ := ih v (nd.filter _) hv (by omega)
        constructor
        · rw [assemble]
          apply Nat.le_trans (Nat.add_le_add_right (nodes_wrap _ _ _ _) _)
          simp only [nodes]
          have := combine_bounds a c (Nat.le_refl _) total
          change nodes (assemble root rs fuel u) + nodes (assemble root rs fuel v) +
            1 + rs.length + (rs.length + 1) ≤ 2*xs.length*(rs.length+1)
          omega
        · exact combine_bounds b d (scans_le rs.length len) total

/-- Lower and upper each visit every node in the child. -/
def compileWork : Tree → Nat
  | .leaf _ => 1
  | .join a b => compileWork a + compileWork b + 1
  | .quota _ _ a => compileWork a + 2*nodes a + 1

theorem compileWork_le (s : Tree) : compileWork s ≤ nodes s * nodes s := by
  induction s <;> simp only [compileWork,nodes,Nat.add_mul,Nat.mul_add,Nat.mul_one,
    Nat.one_mul] <;> omega

theorem mass_compile_le (s : Tree) : Two.mass (TwoCompile.compile s) ≤ 3*nodes s := by
  induction s <;> simp [TwoCompile.compile, Two.mass, nodes] <;> omega

/-- Allow one dummy leaf for the empty input. -/
def treeBound (n r : Nat) := 1 + 2*n*(r+1)

private theorem build_bounds (xs : IDs) (rs : List Rule) (nd : xs.Nodup) :
    nodes (buildTree xs rs) ≤ treeBound xs.length rs.length ∧
      assemblyWork xs rs xs.length xs ≤ 1 + 2*xs.length*scans xs.length xs.length rs.length := by
  by_cases h : xs = []
  · subst xs
    simp [nodes, buildTree, assemble, assemblyWork, treeBound]
  obtain ⟨a,b⟩ := assembly_bounds xs rs xs.length xs nd h (Nat.le_refl _)
  unfold treeBound buildTree
  omega

def massBound (n r : Nat) := 3 * (treeBound n r + 1)

theorem mass_fixed (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    Two.mass (TwoCompile.fixed (buildTree xs rs) k) ≤ massBound xs.length rs.length := by
  apply Nat.le_trans (mass_compile_le _)
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_right (build_bounds xs rs nd).1 _)

/-- Includes the initial length scan to set the fuel. Charge the dummy
compilation even when the flat solver takes its empty-input shortcut. -/
def frontWork (xs : IDs) (rs : List Rule) (k : Nat) :=
  xs.length + assemblyWork xs rs xs.length xs +
    compileWork (.quota k k (buildTree xs rs))

def frontBound (n r : Nat) :=
  n + (1 + 2*n*scans n n r) + (treeBound n r + 1)*(treeBound n r + 1)

theorem frontWork_le (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    frontWork xs rs k ≤ frontBound xs.length rs.length := by
  obtain ⟨a,b⟩ := build_bounds xs rs nd
  have h := Nat.add_le_add_right a 1
  exact Nat.add_le_add (Nat.add_le_add_left b _)
    (Nat.le_trans (compileWork_le _) (Nat.mul_le_mul h h))

end LinearMatroid.TwoFamily
