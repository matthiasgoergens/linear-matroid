import Std

/-! Charging repeated ordered cuts on a path of intact packets. -/
namespace LinearMatroid.PacketTree

/-- Each packet has a code for its first separating node, 0 for no
separation. Adjacent positive repetitions are paid from shuffle entropy. -/
def repeats : List Nat → Nat
  | [] | [_] => 0
  | x::y::t => (if x = y ∧ x ≠ 0 then 1 else 0) + repeats (y::t)

def uncut (p : List Nat) := (p.filter (· == 0)).length

/-- Number the ordered nodes from leaf to root. A positive code may
fall, stay the same or disappear, but can never increase. -/
theorem path (p : List Nat) (desc : p.Pairwise (· ≥ ·)) (d : Nat)
    (bound : ∀ x ∈ p, x ≤ d) :
    p.length ≤ d + repeats p + uncut p := by
  induction p generalizing d with
  | nil => simp
  | cons x t ih =>
    obtain ⟨le,sorted⟩ := List.pairwise_cons.mp desc
    have xd := bound x (by simp)
    have weak := ih sorted x le
    cases t with
    | nil =>
      by_cases e : x = 0 <;> simp [repeats,uncut,e] <;> omega
    | cons y t =>
      have yx := le y (by simp)
      have strong := ih sorted y (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp sorted).1 z h)
      rw [repeats, List.length_cons]
      have eq : uncut (x::y::t) = (if x = 0 then 1 else 0) + uncut (y::t) := by
        by_cases e : x = 0 <;> simp [uncut,e,Nat.add_comm]
      rw [eq]
      split <;> split <;> omega

/-- Every internal packet adds four padding labels. -/
theorem packet_size (g leaves internal size : Nat)
    (count : internal ≤ leaves) (eq : size = g*leaves + 4*internal) :
    size ≤ (g+4)*leaves := by rw [Nat.add_mul]; omega

theorem combine (depth leaves nodes entropy score volume g : Nat)
    (paths : depth * leaves ≤ volume + nodes + (g+4)*score)
    (charge : 4*nodes ≤ entropy + 4*leaves) :
    4*(depth*leaves) ≤ 4*volume + entropy + 4*leaves + 4*((g+4)*score) := by omega

end LinearMatroid.PacketTree
