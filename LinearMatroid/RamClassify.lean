import LinearMatroid.RamSolve
namespace LinearMatroid.Ram
open Offline Comparison Two Two.Direct TwoHeap

def both (p q : Nat → Run Bool) (x : Nat) : Run Bool :=
  let a := p x
  let b := q x
  ⟨a.val && !b.val,a.steps+b.steps+32⟩

def classify (s : Tree) (le : Oracle) : Run Result :=
  let xs := enumIds s
  let n := scanLen xs.val
  let c := counts s
  let l := iterate n.val (.batch s [] c.val.size 0) (tie le)
  let h := iterate n.val (.batch s [] 0 c.val.size) (tie le)
  let r := select h.mask xs.val
  let m := select (both l.mask h.mask) xs.val
  let a := select (neg l.mask) xs.val
  ⟨⟨l.calls+h.calls,r.val,m.val,a.val⟩,xs.steps+n.steps+c.steps+l.steps+h.steps+
    r.steps+m.steps+a.steps+32*(n.val+1)*(l.calls+h.calls)+256⟩

@[simp] theorem classify_val (s : Tree) (le : Oracle) :
    (classify s le).val = Direct.classify s le := by
  simp [classify,Direct.classify,←iterate_val,Answer.erase,both,neg,select_val,
    (scanLen_spec _).1,finish,Two.size,n]

private theorem final_three (M : Nat) :
    1000*(M+1)^2 + (16*M+8) + 150*M + budget M M + budget M M +
      (M*(probe M M+40)+8) + (M*(probe M M+probe M M+32+40)+8) +
      (M*(probe M M+16+40)+8) + 32*(M+1)*(70*M)+256 ≤ 10^42*(M+1)^4 := by
  simp only [budget,unit,probe,Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,
    Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem classify_steps {s : Tree} {le : Oracle} (nd : (ids s).Nodup)
    (ord : WeakOrder (ids s) le) :
    (classify s le).steps ≤ 10^42*(mass s+1+1)^4 := by
  let M := mass s+1
  let side := fun b => iterate (n s) (finish b s) (tie le)
  have ns : n s ≤ M := Nat.le_trans (n_le_mass _) (Nat.le_succ _)
  have cap (b : Bool) : (side b).steps ≤ budget M M ∧
      ∀ x, ((side b).mask x).steps ≤ probe M M := by
    have r := tie_spec (represents ord)
    have q := iterate_cap M (n s) (t:=finish b s) (o:=tie le)
      (v:=Decision.encode (ids s) (ranks (ids s) le)) (by simp [M,finish,mass])
      (by simp [n]) (by simpa) (finish_size _ _) (by rw [finish_ids]; exact r)
      (Decision.strict _ _)
    rw [show n (finish b s) = n s by simp [n]] at q
    exact ⟨Nat.le_trans q.1 (Nat.mul_le_mul_right _ (by omega : 2*n s+1 ≤ 2*M+1)),
      fun x => Nat.le_trans (q.2 x) (Nat.mul_le_mul_right _ (Nat.add_le_add_right ns 1))⟩
  obtain ⟨l,pl⟩ := cap true
  obtain ⟨h,ph⟩ := cap false
  have cost : (side true).calls + (side false).calls ≤ 70*n s := by
    have := (oracle_correct s nd le ord).1
    rw [← classify_val] at this
    simp only [classify,enumIds_val,(scanLen_spec _).1,counts_val] at this
    exact this
  have sel (f : Nat → Run Bool) (p : Nat) (ok : ∀ x, (f x).steps ≤ p) :
      (select f (ids s)).steps ≤ M*(p+40)+8 :=
    Nat.le_trans (select_steps f _ p ok) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ns) _)
  have r := sel _ _ ph
  have m := sel (both (side true).mask (side false).mask) (probe M M+probe M M+32)
    (fun x => Nat.add_le_add_right (Nat.add_le_add (pl x) (ph x)) _)
  have a := sel (neg (side true).mask) (probe M M+16) (fun x => Nat.add_le_add_right (pl x) _)
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.add_le_add_right ns 1))
    (Nat.le_trans cost (Nat.mul_le_mul_left 70 ns))
  have t := Nat.le_trans (enumIds_steps s)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (show mass s ≤ M from Nat.le_succ _) 1) 2))
  have c := counts_linear s
  apply Nat.le_trans _ (final_three M)
  simp only [classify,enumIds_val,(scanLen_spec _).1,(scanLen_spec _).2,counts_val]
  simp only [side,n,finish,Two.size,ite_true,Bool.false_eq_true,ite_false] at *
  have : mass s ≤ M := Nat.le_succ _
  omega

theorem classify_correct {s : Tree} {le : Oracle} (nd : (ids s).Nodup)
    (ord : WeakOrder (ids s) le) :
    let a := classify s le
    let spec := reference (Decision.encode (ids s) (ranks (ids s) le)) s
    a.steps ≤ 10^42*(mass s+1+1)^4 ∧ a.val.calls ≤ 70*n s ∧
    ∀ x ∈ ids s, (x ∈ a.val.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ a.val.live ↔ x ∈ spec.live) ∧ (x ∈ a.val.accepted ↔ x ∈ spec.accepted) := by
  refine ⟨classify_steps nd ord,?_⟩
  rw [classify_val]
  exact oracle_correct s nd le ord

end LinearMatroid.Ram
