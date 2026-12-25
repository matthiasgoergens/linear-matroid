import LinearMatroid.Cover

/-! Tight masks on the actual prefixes. A mask is stored with a quota
at least the number of final winners it contains. -/
namespace LinearMatroid.SparseQuotas

/-- a counts early winners inside, c,d early winners and losers outside.
e counts later winners inside the mask. -/
theorem tight {a c d e k : Nat} (valid : a+e ≤ k) :
    a+c = k+(c+d) ↔ d = 0 ∧ e = 0 ∧ k = a := by
  omega

/-- Restrict to any set of unresolved labels. w known winners
inside the mask precede this cut, f known winners follow
it. Tightness survives subtracting all removed winners inside.
The outside count g consists of removed winners by tightness. -/
theorem restrictWitness {a k o w f g : Nat}
    (exactAt : a+w+g = k+(o+g)) (future : f = 0) (paid : w+f ≤ k) :
    a = k-(w+f)+o := by omega

theorem restrictValid {a w k : Nat} (valid : a+w ≤ k) :
    a ≤ k-w := by omega

/-- On the left the split mask is full and becomes the total cap.
On the right it is empty with quota zero and becomes cardinality. -/
theorem splitMask {k a b : Nat} (exactAt : k = a+b) :
    k-b = a ∧ k-(a+b) = 0 := by omega

/-- Restricted masks are charged by the smaller of support and
complement. No incidence can be charged twice. -/
theorem restrictCost {s t i j u v : Nat}
    (inside : i+j ≤ s) (outside : u+v ≤ t) :
    min i u + min j v ≤ min s t := by omega

/-- l remaining early labels lie inside the split mask, r remaining
late labels outside. The two halves differ by at most one. -/
theorem pay {n l r s t b bl br : Nat} (size : 2 ≤ n)
    (early : 2*l ≤ n+1) (late : 2*r ≤ n+1)
    (inside : l ≤ s) (outside : r ≤ t)
    (spent : bl+br+min s t ≤ b) :
    n + 3*(l+bl) + 3*(r+br) ≤ 3*(n+b) := by
  omega

/-- Recursion tree accounting, counting a scan even at leaves. -/
inductive Bill : Nat → Nat → Nat → Prop
  | leaf (n b : Nat) : Bill n b n
  | branch {n b l r s t bl br x y : Nat}
      (size : 2 ≤ n) (early : 2*l ≤ n+1) (late : 2*r ≤ n+1)
      (inside : l ≤ s) (outside : r ≤ t)
      (spent : bl+br+min s t ≤ b)
      (left : Bill l bl x) (right : Bill r br y) : Bill n b (n+x+y)

theorem linear {n b c : Nat} (h : Bill n b c) : c ≤ 3*(n+b) := by
  induction h with
  | leaf => omega
  | branch size early late inside outside spent _ _ ih jh =>
    have := pay size early late inside outside spent
    omega

/-- The two child centres cost at most their differences from the
pivot. Each centre is charged once and all its rows pay Hamming
distance to it. Here a and b are the two sides of the centre. -/
theorem star {a b s t d left right : Nat}
    (near : s ≤ a+d) (far : t ≤ b+d)
    (remaining : left+right ≤ min a b)
    (mismatch : left+right ≤ d) :
    2*(left+right)+min s t ≤ 2*(min a b+d) := by omega

/-- Local greedy increments in the interval minor and prefix counts
from the outside of J recover the tight quota at the middle set F. -/
theorem compile {i w o p f x : Nat}
    (localRank : i+w ≤ f+x) (witness : p = f+(x+o))
    (valid : p ≤ i+(w+o)) : p = i+(w+o) := by omega

/-- The local winners are all retained when greedily solving on J.
Global winners inside J are also retained. -/
theorem capacity {base localWins globalIn total : Nat}
    (disjoint : globalIn+localWins ≤ total) (rank : total = base+localWins) :
    globalIn ≤ base := by omega

open Classical
variable {α : Type}

/-- Any pointwise sandwich that holds on a prefix remains a sandwich
after restricting to an arbitrary subset of labels. -/
def Separates (G S P : Mask α) :=
  (∀ x, P x → ¬ G x → S x) ∧ (∀ x, G x → S x → P x)

theorem restrictCut {G S P : Mask α} (h : Separates G S P) (R : Mask α) :
    Separates G (fun x => S x ∧ R x) (fun x => P x ∧ R x) := by
  exact ⟨fun x hx g => ⟨h.1 x hx.1 g, hx.2⟩,
         fun x g hx => ⟨h.2 x g hx.1, hx.2⟩⟩

/-- The compiled set is J minus the local winners. For a given
prefix let F be a witness between I and J. The count argument
above supplies tightness. This lemma proves quota validity on sets
via the two restriction inclusions. -/
theorem disjointSets {G W H J : Mask α} (localIn : Sub W H)
    (globalIn : ∀ x, G x → J x → H x) :
    Sub (fun x => (G x ∧ J x ∧ ¬ W x) ∨ W x) H ∧
    (∀ x, (G x ∧ J x ∧ ¬ W x) → ¬ W x) := by
  exact ⟨fun x hx => hx.elim (fun e => globalIn x e.1 e.2.1) (localIn x),
         fun _ e => e.2.2⟩

end LinearMatroid.SparseQuotas
