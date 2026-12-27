import LinearMatroid.SwapComponents

/-! Connectivity of the possible partners of a single label. -/
namespace LinearMatroid.SwapLink
open Classical SwapComponents
noncomputable section
variable {α : Type} {M : Rank α} {p : α → α → Prop} {x y z : α} {B : Mask α}

def wins (M : Rank α) (x : α) (S : Mask α) := M.r S < M.r (add x S)

def linked (M : Rank α) (p : α → α → Prop) (x : α) (B : Mask α) :=
  ∀ y z, edge M p x y → edge M p x z → edge M p y z → (B y ↔ B z)

theorem dropEdge {A : Mask α} (i : ideal p A) (a : avail p A x) (b : avail p A y)
    (ne : x ≠ y) (w : wins M x A) (l : ¬wins M x (add y A)) :
    edge M p x y := by
  refine ⟨ne,A,i,a,b,?_⟩
  unfold wins at *
  omega

theorem plus {A : Mask α} (i : ideal p A) (a : avail p A y) :
    ideal p (add y A) := by unfold ideal avail add at *; grind

theorem more {A : Mask α} (a : avail p A x) (ne : x ≠ y) :
    avail p (add y A) x := ⟨fun h => h.elim ne a.1,fun t u => .inr (a.2 t u)⟩

/-- A single ideal witnessing a possible change of the dropping partner. -/
def turn (M : Rank α) (p : α → α → Prop) (x y z : α) :=
  ∃ A, ideal p A ∧ avail p A x ∧ avail p A y ∧ avail p A z ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ wins M x A ∧ ¬wins M x (add y (add z A)) ∧
    (wins M x (add y A) ↔ wins M x (add z A))

def localLink (M : Rank α) (p : α → α → Prop) (x : α) (B : Mask α) :=
  ∀ y z, turn M p x y z → (B y ↔ B z)

theorem edges (t : turn M p x y z) :
    edge M p x y ∧ edge M p x z ∧ edge M p y z := by
  obtain ⟨A,i,a,b,c,xy,xz,yz,w,l,same⟩ := t
  have comm : add z (add y A) = add y (add z A) := by funext t; simp [add,or_left_comm]
  have l' : ¬wins M x (add z (add y A)) := by rw [comm]; exact l
  have a₁ := M.diminish y A (add z A) (fun _ u => .inr u)
  have a₂ := M.diminish y (add x A) (add z (add x A)) (fun _ u => .inr u)
  have eq (t : α) (S : Mask α) : add t (add x S) = add x (add t S) := by
    funext v; simp [add,or_left_comm]
  rw [eq z,eq y,eq y] at a₂
  have d := M.step x A
  have e := M.step x (add y A)
  have f := M.step x (add z A)
  have g := M.step x (add y (add z A))
  by_cases t : wins M x (add y A)
  · refine ⟨(dropEdge (plus i c) (more a xz) (more b yz) xy (same.mp t) l),
      (dropEdge (plus i b) (more a xy) (more c yz.symm) xz t l'),
      ⟨yz,add x A,plus i a,more b xy.symm,more c xz.symm,?_⟩⟩
    rw [eq z,eq y,eq y]
    have := same.mp t
    unfold wins at *
    omega
  · refine ⟨(dropEdge i a b xy w t), (dropEdge i a c xz w (mt same.mpr t)),
      ⟨yz,A,i,b,c,?_⟩⟩
    have := mt same.mpr t
    unfold wins at *
    omega

theorem weaken (h : linked M p x B) : localLink M p x B :=
  fun u v t => h u v (edges t).1 (edges t).2.1 (edges t).2.2

/-- Two steps can change the colour of the first drop only if all
three edges occur. -/
theorem triangle (h : linked M p x B) {A : Mask α} (i : ideal p A)
    (a : avail p A x) (b : avail p A y) (c : avail p A z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (w : wins M x A) (l : ¬wins M x (add y (add z A)))
    (same : wins M x (add y A) ↔ wins M x (add z A)) : B y ↔ B z := by
  exact weaken h y z ⟨A,i,a,b,c,xy,xz,yz,w,l,same⟩

/-- Colour of the first step at which x loses, peeling a fixed
reverse linear extension. Used only on prefixes where x loses. -/
def colour (p : α → α → Prop) (M : Rank α) (x : α) (B : Mask α) : List α → Mask α → Prop
  | [], _ => False
  | y::ys, A => if A y ∧ ¬ p y x then (if wins M x (erase A y) then B y else colour p M x B ys (erase A y)) else colour p M x B ys A

theorem last (tr : ∀ a b c, p a b → p b c → p a c) (h : localLink M p x B) (irr : ∀ v, ¬p v v)
    (xs : List α) (o : order p xs) (A : Mask α) (i : ideal p A)
    (a : avail p A x) (b : avail p A y) (xy : x ≠ y)
    (ins : ∀ t, A t → ¬p t x → t ∈ xs) (m : y ∈ xs) (l : ¬wins M x (add y A)) :
    colour p M x B xs (add y A) ↔
      (if wins M x A then B y else colour p M x B xs A) := by
  induction xs generalizing A with
  | nil => simp at m
  | cons z zs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    have ny : ¬ p y x := fun u => b.1 (a.2 y u)
    by_cases yz : y = z
    · subst z
      have e : erase (add y A) y = A := by funext v; unfold erase add; have := b.1; grind
      have f : erase A y = A := by funext v; unfold erase; have := b.1; grind
      simp [colour,e,ny,b.1,show add y A y from Or.inl rfl]
    have my := (List.mem_cons.mp m).resolve_left yz
    let D := erase A z
    have sub : ∀ t, D t → ¬p t x → t ∈ zs := fun t v n => (List.mem_cons.mp (ins t v.1 n)).resolve_left v.2
    by_cases zA : A z ∧ ¬ p z x
    · have di := peel i (y:=z) (fun t u n e => first t (sub t ⟨u,n⟩
        (fun tx => zA.2 (tr z t x e tx))) e)
      have dy : avail p D y :=
        ⟨fun v => b.1 v.1,fun t u => ⟨b.2 t u,fun e => first y my (e ▸ u)⟩⟩
      have comm : erase (add y A) z = add y D := by
        funext v; unfold D erase add; grind
      have xz : x ≠ z := fun e => a.1 (e.symm ▸ zA.1)
      have zx := zA.2
      have dx : avail p D x :=
        ⟨fun v => a.1 v.1,fun t u => ⟨a.2 t u,fun e => zx (e ▸ u)⟩⟩
      have dz : avail p D z :=
        ⟨fun v => v.2 rfl,fun t u => ⟨i t z u zA.1,fun e => irr z (e ▸ u)⟩⟩
      have back : add z D = A := by funext v; unfold D add erase; grind
      have tri := fun w l same => h y z ⟨D,di,dx,dy,dz,xy,xz,yz,w,l,same⟩
      rw [back] at tri
      have u : wins M x A → wins M x D := Rank.smaller (fun _ v => v.1)
      have v : wins M x (add y D) → wins M x D := Rank.smaller (fun _ v => Or.inr v)
      have recu := ih tail D di dx dy sub my
      rw [colour,colour,comm]
      have az : add y A z := .inr zA.1
      rw [ite_eq_left ⟨az,zx⟩,ite_eq_left zA]
      unfold D at *
      grind
    · have na : ¬ (add y A z ∧ ¬ p z x) := by unfold add; grind
      have s : ∀ t, A t → ¬ p t x → t ∈ zs := fun t u n => sub t ⟨u,by grind⟩ n
      rw [colour,colour,ite_eq_right na,ite_eq_right zA]
      exact ih tail A i a b s my l

variable (tr : ∀ a b c, p a b → p b c → p a c) (h : localLink M p x B)
    (irr : ∀ v, ¬p v v) (xs : List α) (o : order p xs) (full : ∀ t, t ∈ xs)
include tr h irr o full

theorem extend (A : Mask α) (i : ideal p A) (a : avail p A x) (l : ¬ wins M x A)
    (ys : List α) (ord : order p ys) (J : Mask α) (j : ideal p J)
    (sub : Sub A J) (nx : ¬ J x) (ins : ∀ t, J t → ¬A t → t ∈ ys) :
    colour p M x B xs J ↔ colour p M x B xs A := by
  induction ys generalizing J with
  | nil =>
    have eq : J = A := by
      simp at ins
      exact funext fun v => propext ⟨ins v,sub v⟩
    rw [eq]
  | cons v vs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases diff : J v ∧ ¬ A v
    · let D := erase J v
      have m : ∀ t, D t → ¬A t → t ∈ vs := fun t d n =>
        (List.mem_cons.mp (ins t d.1 n)).resolve_left d.2
      have di := peel j (y:=v) (fun t u n e => first t
        (m t ⟨u,n⟩ (fun k => diff.2 (i v t e k))) e)
      have ad : Sub A D := fun t u => ⟨sub t u,fun e => diff.2 (e ▸ u)⟩
      have dx : avail p D x := ⟨fun u => nx u.1,fun t e => ad t (a.2 t e)⟩
      have dv : avail p D v :=
        ⟨fun u => u.2 rfl,fun t e => ⟨j t v e diff.1,fun eq => irr v (eq ▸ e)⟩⟩
      have ne : x ≠ v := fun e => nx (e.symm ▸ diff.1)
      have ld : ¬wins M x D := fun w => l (Rank.smaller ad w)
      have ldv : ¬wins M x (add v D) := fun w => ld (Rank.smaller (fun _ k => Or.inr k) w)
      have r := last tr h irr xs o D di dx dv ne (fun t _ _ => full t) (full v) ldv
      rw [ite_eq_right ld,show add v D = J by funext t; unfold D erase add; grind] at r
      exact r.trans (ih tail D di ad dx.1 m)
    · exact ih tail J j sub nx (fun t u n =>
        (List.mem_cons.mp (ins t u n)).resolve_left (by grind))

theorem witness (e : edge M p x y) :
    colour p M x B xs (fun t => t ≠ x ∧ ¬p x t) ↔ B y := by
  obtain ⟨ne,A,i,a,b,s⟩ := e
  have := M.step x A
  have := M.step x (add y A)
  have w : wins M x A := by unfold wins; omega
  have l : ¬wins M x (add y A) := by unfold wins; omega
  have r := last tr h irr xs o A i a b ne (fun t _ _ => full t) (full y) l
  rw [ite_eq_left w] at r
  have ai := plus i b
  have ax := more a ne
  refine Iff.trans (extend tr h irr xs o full _ ai ax l xs o _ ?_ ?_ (fun u => u.1 rfl)
    (fun t _ _ => full t)) r
  · intro u v uv k
    exact ⟨fun e => k.2 (e ▸ uv),fun xu => k.2 (tr x u v xu uv)⟩
  · intro t v
    exact ⟨fun e => ax.1 (e ▸ v),fun xt => ax.1 (ai x t xt v)⟩

theorem localConnected (ey : edge M p x y) (ez : edge M p x z) : B y ↔ B z :=
  (witness tr h irr xs o full ey).symm.trans (witness tr h irr xs o full ez)

omit h tr irr o full in
theorem connected (trans : ∀ a b c, p a b → p b c → p a c) (links : linked M p x B)
    (ir : ∀ v, ¬p v v) (ys : List α) (ord : order p ys) (all : ∀ t, t ∈ ys) (ey : edge M p x y) (ez : edge M p x z) :
    B y ↔ B z := localConnected trans (weaken links) ir ys ord all ey ez

omit h in
theorem matching (none : ∀ u v, edge M p x u → edge M p x v → ¬edge M p u v)
    (ey : edge M p x y) (ez : edge M p x z) : y = z := by
  have sep : linked M p x (fun t => y = t) :=
    fun u v a b c => (none u v a b c).elim
  exact (localConnected tr (weaken sep) irr xs o full ey ez).mp rfl

end
end LinearMatroid.SwapLink
