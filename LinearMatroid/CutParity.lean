import LinearMatroid.FaceComponents

/-! A single fixed parity over greedy scans certifies the whole cut. -/
namespace LinearMatroid.CutParity
open Classical SwapComponents FaceComponents
variable {α : Type} {M : Rank α} {p : α → α → Prop} {B : Mask α}

def bit (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => f x ^^ bit f xs

theorem recover (f g : α → Bool) (xs : List α) :
    (bit f xs ^^ bit (fun x => f x ^^ g x) xs) = bit g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [bit]
    generalize bit f xs = a, bit (fun x => f x ^^ g x) xs = b, bit g xs = c at *
    revert ih
    generalize f x = d, g x = e
    decide +revert

private theorem extendBoth (irr : ∀ x, ¬ p x x)
    {S : Mask α} (si : ideal p S) {a b : Nat}
    (u : Scan M p B S a) (v : Scan M p B S b)
    (xs : List α) (ord : order p xs) (T : Mask α) (ti : ideal p T)
    (sub : Sub S T) (cover : ∀ z, T z → ¬ S z → z ∈ xs) :
    ∃ k, Scan M p B T (a+k) ∧ Scan M p B T (b+k) := by
  induction xs generalizing T with
  | nil =>
    have eq : T = S := by
      funext z
      exact propext ⟨fun h => Classical.byContradiction fun n => List.not_mem_nil (cover z h n), sub z⟩
    subst T
    exact ⟨0,u,v⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : T x ∧ ¬ S x
    · have mx : ∀ z, T z → z ≠ x → ¬ p x z := by
        intro z hz ne e
        exact head z ((List.mem_cons.mp (cover z hz (fun s => h.2 (si x z e s)))).resolve_left ne) e
      obtain ⟨k,l,r⟩ := ih tail (erase T x) (peel ti mx)
        (fun z s => ⟨sub z s, by intro e; subst z; exact h.2 s⟩)
        (fun z t n => (List.mem_cons.mp (cover z t.1 n)).resolve_left t.2)
      have av : avail p (erase T x) x :=
        ⟨fun e => e.2 rfl, fun z e => ⟨ti z x e h.1, by intro eq; subst z; exact irr x e⟩⟩
      have eq : add x (erase T x) = T := by
        funext z
        simp only [add,erase]
        grind
      have l' := l.next x av
      have r' := r.next x av
      rw [eq,Nat.add_assoc] at l' r'
      exact ⟨_,l',r'⟩
    · apply ih tail T ti sub
      intro z t n
      exact (List.mem_cons.mp (cover z t n)).resolve_left (by grind)

theorem separates (irr : ∀ x, ¬ p x x) (xs : List α)
    (ord : order p xs) (full : ∀ x, x ∈ xs)
    (fixed : ∀ a b, Scan M p B allItems a → Scan M p B allItems b → a%2 = b%2) :
    closed M p B := by
  rintro x y ⟨ne,S,si,hx,hy,strict⟩
  obtain ⟨k,u,_⟩ := extendBoth irr (fun _ _ _ h => False.elim h)
    (Scan.start (M := M) (B := B)) Scan.start xs ord S si
    (fun _ h => False.elim h) (fun z _ _ => full z)
  have l := (u.next x hx).next y
    ⟨fun e => e.elim (Ne.symm ne) hy.1, fun z e => Or.inr (hy.2 z e)⟩
  have r := (u.next y hy).next x
    ⟨fun e => e.elim ne hx.1, fun z e => Or.inr (hx.2 z e)⟩
  have eq : add y (add x S) = add x (add y S) := by
    funext z
    simp only [add]
    grind
  rw [eq] at l
  have ii : ideal p (add x (add y S)) := by
    intro a b e h
    rcases h with rfl | rfl | t
    · exact Or.inr (Or.inr (hx.2 a e))
    · exact Or.inr (Or.inr (hy.2 a e))
    · exact Or.inr (Or.inr (si a b e t))
  obtain ⟨_,l',r'⟩ := extendBoth irr ii l r xs ord allItems
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun z _ _ => full z)
  have par := fixed _ _ l' r'
  have sx := M.step x S
  have sy := M.step y S
  have xy := M.step x (add y S)
  have yx := M.step y (add x S)
  rw [eq] at yx
  simp only [jump,eq] at par
  by_cases bx : B x <;> by_cases by' : B y <;> simp [bx,by'] at par ⊢ <;> omega

theorem exactCount (irr : ∀ x, ¬ p x x) (xs : List α)
    (ord : order p xs) (full : ∀ x, x ∈ xs)
    (fixed : ∀ a b, Scan M p B allItems a → Scan M p B allItems b → a%2 = b%2)
    {a b : Nat} (l : Scan M p B allItems a) (r : Scan M p B allItems b) : a = b := by
  have hc := separates irr xs ord full fixed
  exact (invariant hc irr xs ord full l).2.symm.trans (invariant hc irr xs ord full r).2

end LinearMatroid.CutParity
