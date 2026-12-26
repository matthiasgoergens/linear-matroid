import LinearMatroid.DotWindow

/-! Put a predecessor-closed set first and a successor-closed set last.
Crossing dots then require a directed path between the two sets. -/
namespace LinearMatroid.DotReach
open Classical InversionMatch DotCells
noncomputable section
variable {α : Type}

def key (p : Order α) (E : Mask α) (x : α) :=
  if E x then p.pos x else p.size + p.pos x

def front (p : Order α) (E : Mask α) : Order α where
  pos := key p E
  size := p.size + p.size
  bound x := by have := p.bound x; unfold key; split <;> omega
  inj := by
    intro x y h
    have := p.bound x
    have := p.bound y
    apply p.inj
    unfold key at h
    split at h <;> split at h <;> omega

theorem initial {p : Order α} {E : Mask α} {x z : α}
    (h : E x) (le : (front p E).pos z ≤ (front p E).pos x) : E z := by
  have := p.bound x
  change key p E z ≤ key p E x at le
  by_cases hz : E z
  · exact hz
  simp [key,h,hz] at le
  omega

theorem preserve {p : Order α} {E : Mask α} {x z : α}
    (h : E z → E x) (le : p.pos x ≤ p.pos z) :
    (front p E).pos x ≤ (front p E).pos z := by
  have := p.bound x
  change key p E x ≤ key p E z
  unfold key
  split <;> split <;> grind

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full
variable {M : Rank α} {p q : Order α}

theorem fixed (h : ∀ z b, fund M p z b → q.pos b ≤ q.pos z) :
    win M p = win M q := by
  have same {x y} (d : dot M p q x y) : x = y :=
    dotCell xs full (canonical xs full M p) (fun a => x = a)
      (fun z b f lt => False.elim (Nat.not_lt_of_ge (h z b f) lt)) d rfl
  funext x
  apply propext
  constructor
  · intro w
    obtain ⟨y,d⟩ := existsDot w q
    exact (same d).symm ▸ source (transpose d)
  · intro w
    obtain ⟨y,d⟩ := existsDot w p
    exact same (transpose d) ▸ source (transpose d)

theorem keep {E : Mask α} (h : ∀ z b, fund M p z b → E z → E b) :
    win M p = win M (front p E) :=
  fixed xs full fun z b f => preserve (h z b f) ((canonical xs full M p).early z b f)

/-- A preorder containing forced comparisons. Reflexive edges allow paths
of length zero. -/
structure Before (p : Order α) where
  rel : α → α → Prop
  refl : ∀ a, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  le : ∀ {a b}, rel a b → p.pos a ≤ p.pos b

variable {β γ : Type}

/-- From y follow Q forwards, cross one column boundary at the Q basis,
then follow P forwards into D. -/
def route (M : Rank α) (P : Before p) (Q : Before q) (col : α → γ)
    (D : Mask α) (y : α) :=
  ∃ u z x, Q.rel y u ∧ fund M q z u ∧ col u ≠ col z ∧ ¬P.rel u z ∧
    P.rel z x ∧ D x

/-- Simultaneous Hall witness. For each source set D one bijection works
for all its members. Its image on D stays inside ordinary neighbours
plus route endpoints. -/
theorem exposure (P : Before p) (Q : Before q) (row : α → β) (col : α → γ)
    (hp : ∀ z b, fund M p z b → P.rel b z)
    (hq : ∀ z b, fund M q z b → Q.rel b z)
    (hr : ∀ z b, fund M p z b → row b ≠ row z → Q.rel b z)
    (D : Mask α) :
    ∃ p' q' : Order α, win M p = win M p' ∧ win M q = win M q' ∧
      ∀ x y, dot M p' q' x y → x ≠ y →
        row x = row y ∧ ¬P.rel y x ∧ ¬Q.rel x y ∧
        (D x → col x ≠ col y → route M P Q col D y) := by
  let E : Mask α := fun a => ∃ x, P.rel a x ∧ D x
  let T := route M P Q col D
  have ec (a b : α) (h : P.rel a b) (e : E b) : E a := by
    obtain ⟨x,r,d⟩ := e
    exact ⟨x,P.trans h r,d⟩
  have tc (a b : α) (h : Q.rel a b) (t : T b) : T a := by
    obtain ⟨u,z,x,r,f,k,l,s,d⟩ := t
    exact ⟨u,z,x,Q.trans h r,f,k,l,s,d⟩
  have wp := keep xs full (E := E) (fun z b f => ec b z (hp z b f))
  have wq := keep xs full (E := T) (fun z b f => tc b z (hq z b f))
  have lp {a b} (h : P.rel a b) := preserve (ec a b h) (P.le h)
  have lq {a b} (h : Q.rel a b) := preserve (tc a b h) (Q.le h)
  refine ⟨_,_,wp,wq,?_⟩
  intro x y d ne
  refine ⟨?_,fun r => Nat.not_lt_of_ge (lp r) (direction (transpose d) (Ne.symm ne)),
    fun r => Nat.not_lt_of_ge (lq r) (direction d ne),?_⟩
  · apply dotCell xs full (canonical xs full M (front p E)) (fun a => row x = row a) _ d rfl
    intro z b f lt
    change fund M (front p E) z b at f
    unfold fund at f
    rw [← wp] at f
    have eq : row b = row z :=
      byContradiction fun n => Nat.not_lt_of_ge (lq (hr z b f n)) lt
    simp [eq]
  · intro dx diff
    obtain ⟨z,u,f,le,_,lt,after,cross⟩ :=
      DotWindow.crossing xs full (fun a => col a = col y) (transpose d) rfl diff
    unfold fund at f
    rw [← wq] at f
    obtain ⟨v,rel,dv⟩ := initial (E := E) ⟨x,P.refl x,dx⟩ le
    have tu : T u := ⟨u,z,v,Q.refl u,f,by grind,fun r => Nat.not_lt_of_ge (lp r) lt,rel,dv⟩
    exact initial tu after

/-- A row's source subset has an equally long duplicate-free list of
neighbours. A route may lead to a different source in that subset. -/
theorem hall (P : Before p) (Q : Before q) (row : α → β) (col : α → γ)
    (hp : ∀ z b, fund M p z b → P.rel b z)
    (hq : ∀ z b, fund M q z b → Q.rel b z)
    (hr : ∀ z b, fund M p z b → row b ≠ row z → Q.rel b z)
    (l : List α) (nd : l.Nodup)
    (src : ∀ a ∈ l, win M p a ∧ ¬win M q a) :
    ∃ r : List α, r.Nodup ∧ l.length = r.length ∧
      ∀ y ∈ r, win M q y ∧
        ∃ x ∈ l, row x = row y ∧ ¬P.rel y x ∧ ¬Q.rel x y ∧
          (col x = col y ∨ route M P Q col (fun a => a ∈ l) y) := by
  obtain ⟨s,t,ws,wt,ok⟩ := exposure xs full P Q row col hp hq hr (fun a => a ∈ l)
  have image (k : List α) (sub : ∀ x ∈ k, x ∈ l) (n : k.Nodup) :
      ∃ r : List α, r.Nodup ∧ k.length = r.length ∧
        ∀ y ∈ r, ∃ x ∈ k, dot M s t x y := by
    induction k with
    | nil => exact ⟨[],by simp⟩
    | cons a k ih =>
      obtain ⟨na,nk⟩ := List.nodup_cons.mp n
      obtain ⟨r,nr,len,f⟩ := ih (fun x h => sub x (by simp [h])) nk
      have w := (src a (sub a (by simp))).1
      rw [ws] at w
      obtain ⟨y,d⟩ := existsDot w t
      refine ⟨y::r,List.nodup_cons.mpr ⟨?_,nr⟩,by simp [len],?_⟩
      · intro hy
        obtain ⟨b,hb,e⟩ := f y hy
        exact na ((unique (transpose e) (transpose d)) ▸ hb)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|h
        · exact ⟨a,by simp,d⟩
        obtain ⟨b,hb,e⟩ := f v h
        exact ⟨b,by simp [hb],e⟩
  obtain ⟨r,n,len,f⟩ := image l (by simp) nd
  refine ⟨r,n,len,?_⟩
  intro y hy
  obtain ⟨x,hx,d⟩ := f y hy
  have w := source (transpose d)
  rw [← wt] at w
  have ne : x ≠ y := fun h => (src x hx).2 (h.symm ▸ w)
  obtain ⟨a,b,c,e⟩ := ok x y d ne
  exact ⟨w,x,hx,a,b,c,or_iff_not_imp_left.mpr (e hx)⟩

omit xs full in
/-- Any integer potential on columns. Arc direction is Y to X.
Charge one for a discarded edge and refund the potential increase.
The first projection of a pair is its X endpoint. -/
theorem potential (col : α → γ) (v : γ → Nat) (l : List (α × α))
    (bad : α × α → Prop) (same : ∀ a ∈ l, ¬bad a → col a.1 = col a.2) :
    DotWindow.count bad l +
      (l.map fun a => v (col a.2)).sum ≤
      (l.map fun a => v (col a.1)).sum +
      (l.map fun a => if bad a then 1 + v (col a.2) - v (col a.1) else 0).sum := by
  induction l with
  | nil => simp [DotWindow.count]
  | cons a l ih =>
    have step := ih (fun b hb => same b (by simp [hb]))
    by_cases h : bad a
    · simp [DotWindow.count,h] at step ⊢; omega
    · have eq := same a (by simp) h
      simp [DotWindow.count,h,eq] at step ⊢; omega

end
end LinearMatroid.DotReach
