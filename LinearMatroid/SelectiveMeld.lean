import Std

/-! Local certificate of the table for a selective meld. State bits
are (parent ≥ 1, parent ≥ 2, left ≥ 1, left ≥ 2, right ≥ 1, right ≥ 2). -/
namespace LinearMatroid.SelectiveMeld

def legal (p q u v x y : Bool) : Prop :=
  (y → q) ∧ (q → y) ∧ (q → x) ∧ (x → v) ∧ (v → x) ∧ (v → p) ∧ (p → u) ∧ (u → p)

/-- States 0,1,2 request cardinality, rank and zero. -/
theorem states (p q u v x y : Bool) :
    legal p q u v x y ↔
      (p,q,u,v,x,y) = (false,false,false,false,false,false) ∨
      (p,q,u,v,x,y) = (true,false,true,false,false,false) ∨
      (p,q,u,v,x,y) = (true,false,true,true,true,false) ∨
      (p,q,u,v,x,y) = (true,true,true,true,true,true) := by
  cases p <;> cases q <;> cases u <;> cases v <;> cases x <;> cases y <;> simp [legal]

theorem charge (p q u v x y : Bool) (h : legal p q u v x y) (k : Nat) :
    (if v then k else 0) - (if q then k else 0) =
      if p && !q && x then k else 0 := by
  rcases (states p q u v x y).mp h with a|a|a|a <;> simp at a <;> simp [a.1,a.2.1,a.2.2.2.1,a.2.2.2.2.1]

theorem cheapCount (l r m k : Nat) (valid : r ≤ m) :
    r + min (l + (m-r)) k = min (l + m) (k + r) := by omega

/-- Dualising reverses the inputs. The unclipped new quota is valid
when the original quota is in the nontrivial range. -/
theorem dual (b ra rb x y l r k : Nat)
    (subR : y ≤ b)
    (spanL : ra ≤ l + x) (spanR : rb ≤ r+y)
    (cap : k + rb ≤ ra+b) :
    x+y + min (l + (b-y)) (k+r) - (k+rb) =
      min (y+r-rb+x) ((ra+b-rb-k) + (x+l-ra)) := by omega

end LinearMatroid.SelectiveMeld
