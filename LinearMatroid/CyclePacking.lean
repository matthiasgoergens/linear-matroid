import LinearMatroid.ProjectedVariation

/-! Variation of the number of healthy components containing a broken cycle.
The system abstracts cycles as witnesses and connectivity as a relation. -/
namespace LinearMatroid.CyclePacking
open SplitWidth ProjectedVariation
variable {E C : Type}

def Best (P : C → Prop) (R : C → C → Prop) (n : Nat) :=
  (∃ l : List C, (∀ a ∈ l, P a) ∧ l.Pairwise R ∧ l.length = n) ∧
  ∀ l : List C, (∀ a ∈ l, P a) → l.Pairwise R → l.length ≤ n

structure System (E C : Type) where
  live : Mask E → C → Prop
  ok : Mask E → C → Prop
  apart : Mask E → C → C → Prop
  disj : C → C → Prop
  up : ∀ X Y, le X Y → ∀ a, live X a → live Y a
  down : ∀ X Y, le X Y → ∀ a b, apart Y a b → apart X a b
  sep : ∀ X a b, apart X a b → disj a b
  inheritOk : ∀ X Y, le X Y → ∀ a b, live X a → live Y b →
    ok Y b → ¬disj b a → ok X a
  separate : ∀ Y a b c d, live Y a → live Y b → live Y c → live Y d →
    ¬disj a c → ¬disj b d → apart Y a b → apart Y c d

variable (s : System E C)

def active (X : Mask E) (a : C) := s.live X a ∧ s.ok X a

/-- Split later components into those touching an old packing and fresh ones.
The former inject into earlier healthy components. -/
theorem splitPack (X Y : Mask E) (xy : le X Y) (A : List C)
    (ha : ∀ a ∈ A, s.live X a) (B : List C)
    (hb : ∀ b ∈ B, active s Y b) (pb : B.Pairwise (s.apart Y)) :
    ∃ U V : List C, U.length + V.length = B.length ∧
      (∀ u ∈ U, active s X u ∧ ∃ b ∈ B, ¬s.disj b u) ∧ U.Pairwise (s.apart X) ∧
      (∀ v ∈ V, v ∈ B ∧ ∀ a ∈ A, s.disj v a) ∧ V.Pairwise s.disj := by
  classical
  induction B with
  | nil => exact ⟨[], [], by simp⟩
  | cons b B ih =>
    obtain ⟨h,p⟩ := List.pairwise_cons.mp pb
    obtain ⟨u,v,e,f,g,i,j⟩ := ih (fun c hc => hb c (by simp [hc])) p
    obtain ⟨lb,ob⟩ := hb b (by simp)
    by_cases hit : ∃ a ∈ A, ¬s.disj b a
    · obtain ⟨a,aa,ba⟩ := hit
      refine ⟨a::u,v,by simp; omega,?_,List.pairwise_cons.mpr ⟨?_,g⟩,?_,j⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨⟨ha w aa,s.inheritOk X Y xy w b (ha w aa) lb ob ba⟩,b,by simp,ba⟩
        · obtain ⟨z,c,hc,cw⟩ := f w hw
          exact ⟨z,c,by simp [hc],cw⟩
      · intro w hw
        obtain ⟨z,c,hc,cw⟩ := f w hw
        exact s.down X Y xy a w (s.separate Y b c a w lb
          (hb c (by simp [hc])).1 (s.up X Y xy a (ha a aa))
          (s.up X Y xy w z.1) ba cw (h c hc))
      · intro w hw
        exact ⟨List.mem_cons_of_mem b (i w hw).1,(i w hw).2⟩
    · refine ⟨u,b::v,by simp; omega,?_,g,?_,List.pairwise_cons.mpr ⟨?_,j⟩⟩
      · intro w hw
        obtain ⟨z,c,hc,cw⟩ := f w hw
        exact ⟨z,c,by simp [hc],cw⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨by simp,fun a aa => Classical.byContradiction fun bad => hit ⟨a,aa,bad⟩⟩
        · exact ⟨List.mem_cons_of_mem b (i w hw).1,(i w hw).2⟩
      · exact fun w hw => s.sep Y b w (h w (i w hw).1)

theorem variation (p d : Mask E → Nat) (k : Nat)
    (pack : ∀ X, Best (s.live X) s.disj (p X))
    (gap : ∀ X, Best (active s X) (s.apart X) (d X))
    (bound : ∀ X, p X ≤ k) :
    Cap (fun X => (d X : Int)) k ∧ Cap (fun X => -(d X : Int)) k := by
  have dg (X) : d X ≤ p X := by
    obtain ⟨l,h,q,e⟩ := (gap X).1
    exact e ▸ (pack X).2 l (fun a ha => (h a ha).1) (q.imp (s.sep X _ _))
  have b : Budget (fun X => (d X : Int)) (fun X => p X) k := by
    constructor
    · intro X; have := bound X; omega
    · intro X Y xy
      obtain ⟨l,h,q,e⟩ := (pack X).1
      have := (pack Y).2 l (fun a ha => s.up X Y xy a (h a ha)) q
      omega
    · intro X Y xy
      obtain ⟨A,ha,pa,ea⟩ := (pack X).1
      obtain ⟨B,hb,pb,eb⟩ := (gap Y).1
      obtain ⟨u,v,e,f,g,i,j⟩ := splitPack s X Y xy A ha B hb pb
      have := (gap X).2 u (fun w hw => (f w hw).1) g
      have more : (v ++ A).length ≤ p Y := by
        apply (pack Y).2
        · intro w hw
          rcases List.mem_append.mp hw with hv | hw
          · exact (hb w (i w hv).1).1
          · exact s.up X Y xy w (ha w hw)
        · exact List.pairwise_append.mpr ⟨j,pa,fun w hw => (i w hw).2⟩
      rw [List.length_append] at more
      omega
  refine ⟨sound b,sound (p := fun X => (p X : Int) - d X) ?_⟩
  constructor
  · intro X; have := dg X; have := bound X; omega
  · exact b.rest
  · intro X Y xy; have h : (p X : Int) ≤ p Y := b.up X Y xy; omega

/-- Either direction survives arbitrary common surrounding terms and
minimisation. The rank identity on the local table is an input. -/
theorem projected {α β : Type} (p d : Mask E → Nat) (k : Nat)
    (pack : ∀ X, Best (s.live X) s.disj (p X))
    (gap : ∀ X, Best (active s X) (s.apart X) (d X))
    (bound : ∀ X, p X ≤ k)
    (u : Mask α → Mask β → Mask E)
    (mono : ∀ x y, le x y → ∀ a b, le a b → le (u x a) (u y b))
    (finiteMin : ∀ c : Mask β → Int, ∃ m, Opt c m)
    (f g : Mask α → Mask β → Int) (F G : Mask α → Int)
    (diff : ∀ x a, g x a - f x a = (d (u x a) : Int))
    (sf : Joint f) (sg : Joint g)
    (of' : ∀ x, Opt (f x) (F x)) (og : ∀ x, Opt (g x) (G x)) :
    Cap (fun x => G x - F x) k ∧ Cap (fun x => F x - G x) k := by
  obtain ⟨a,b⟩ := variation s p d k pack gap bound
  exact ⟨contract _ k a u mono finiteMin f g F G diff sf sg of' og,
    contract _ k b u mono finiteMin g f G F
      (fun x z => by have := diff x z; omega) sg sf og of'⟩

end LinearMatroid.CyclePacking
