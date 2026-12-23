import LinearMatroid.TwoCompileRange
import LinearMatroid.Family

/-! Flat lists of arbitrary nested or disjoint lower and upper quotas.
A rule becomes active exactly when the recursive ground set contains
all its global members. This prevents a lower quota from being imposed
independently in the two children of a split. -/
namespace LinearMatroid.TwoFamily
open Offline Decision TwoExchange
open Family (Inside Whole Apart)

structure Rule where
  mem : Test
  lo : Nat
  hi : Nat

def Rule.upper (r : Rule) : Family.Rule := ⟨r.mem,r.hi⟩

def Laminar (xs : IDs) (rs : List Rule) := Family.Laminar xs (rs.map Rule.upper)

def Rule.ok (r : Rule) (n : Nat) := r.lo ≤ n ∧ n ≤ r.hi

def Allows (rs : List Rule) (ys : IDs) := ∀ r ∈ rs, r.ok (ys.countP r.mem)

def Covers (root xs : IDs) (r : Rule) :=
  ∀ z ∈ root, r.mem z = true → z ∈ xs

def Active (root xs : IDs) (rs : List Rule) (ys : IDs) :=
  ∀ r ∈ rs, Covers root xs r → r.ok (ys.countP r.mem)

structure Represents (root xs : IDs) (rs : List Rule) (s : Tree) : Prop where
  perm : (labels s).Perm xs
  sound : ∀ b, Fits s b → Active root xs rs b
  complete : ∀ m : Test, Active root xs rs (xs.filter m) → Fits s (xs.filter m)

private theorem mask_perm {root xs u v : IDs} {rs : List Rule} (p : u.Perm v) :
    Active root xs rs u ↔ Active root xs rs v := by
  unfold Active
  simp only [p.countP_eq]

private theorem sublabels {s : Tree} {b : Bag} (h : Fits s b) : b ⊆ labels s := by
  induction s generalizing b with
  | leaf x => rcases h with rfl|rfl <;> simp [labels]
  | quota l u s ih => exact ih h.1
  | join s t ih jh =>
    obtain ⟨x,y,hx,hy,p⟩ := h
    intro z hz
    rcases List.mem_append.mp (p.subset hz) with l|r
    · exact List.mem_append_left _ (ih hx l)
    · exact List.mem_append_right _ (jh hy r)

/-- Restrict to one side of the split. An active rule on that side
has zero contribution from the other side. -/
private theorem one_side {root xs : IDs} {rs : List Rule} (sub : xs ⊆ root)
    (m p : Test) (h : Active root xs rs (xs.filter m)) :
    Active root (xs.filter p) rs ((xs.filter p).filter m) := by
  intro r hr cov
  have parent : Covers root xs r := fun z hz e => (List.mem_filter.mp (cov z hz e)).1
  have q := (List.filter_append_perm p xs).filter m
  rw [List.filter_append] at q
  have goal := (mask_perm q).mpr h r hr parent
  have n : ((xs.filter (fun x => !p x)).filter m).countP r.mem = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx e
    obtain ⟨ix,nx⟩ := List.mem_filter.mp (List.mem_filter.mp hx).1
    have px := (List.mem_filter.mp (cov x (sub ix) e)).2
    simp [px] at nx
  rwa [List.countP_append,n,Nat.add_zero] at goal

/-- Wrap a node in all the constraints supported on its entire ground.
Vacuous or duplicate bounds need no normalisation. -/
private theorem wrap (root xs : IDs) (rs : List Rule) (s : Tree) :
    ∃ t, labels t = labels s ∧ ∀ b, Fits t b ↔ Fits s b ∧
      ∀ r ∈ rs, Covers root xs r → Whole xs r.mem → r.ok b.length := by
  classical
  induction rs with
  | nil => exact ⟨s,rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨t,e,h⟩ := ih
    by_cases c : Covers root xs r ∧ Whole xs r.mem
    · refine ⟨.quota r.lo r.hi t,e,fun b => ?_⟩
      simp only [Fits,h,List.forall_mem_cons,c.1,c.2,true_implies,Rule.ok]
      grind
    · refine ⟨t,e,fun b => ?_⟩
      rw [h,List.forall_mem_cons]
      grind

private theorem combine {root xs : IDs} {rs : List Rule} (sub : xs ⊆ root)
    (p : Test) (split : ∀ r ∈ rs, Whole xs r.mem ∨ Inside xs r.mem p ∨ Apart xs p r.mem)
    {a b : Tree} (A : Represents root (xs.filter p) rs a)
    (B : Represents root (xs.filter (fun x => !p x)) rs b) :
    ∃ s, Represents root xs rs s := by
  obtain ⟨s,eq,h⟩ := wrap root xs rs (.join a b)
  have t : (labels s).Perm xs := by
    rw [eq]
    exact (A.perm.append B.perm).trans (List.filter_append_perm p xs)
  refine ⟨s,t,?_,?_⟩
  · intro ys hy r hr cov
    obtain ⟨⟨u,v,hu,hv,hp⟩,bound⟩ := (h ys).mp hy
    have il : u ⊆ xs.filter p := fun _ hx => A.perm.subset (sublabels hu hx)
    have ir : v ⊆ xs.filter (fun x => !p x) := fun _ hx => B.perm.subset (sublabels hv hx)
    rcases split r hr with w|left|right
    · have all : ys.countP r.mem = ys.length :=
        List.countP_eq_length.mpr (fun x hx => w x (t.subset (sublabels hy hx)))
      rw [all]
      exact bound r hr cov w
    · have z : v.countP r.mem = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx hrx
        have ⟨ix,nx⟩ := List.mem_filter.mp (ir hx)
        simp [left x ix hrx] at nx
      rw [hp.countP_eq,List.countP_append,z,Nat.add_zero]
      exact A.sound _ hu r hr (fun x hx e =>
        List.mem_filter.mpr ⟨cov x hx e,left x (cov x hx e) e⟩)
    · have z : u.countP r.mem = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have ⟨ix,px⟩ := List.mem_filter.mp (il hx)
        exact right x ix px
      rw [hp.countP_eq,List.countP_append,z,Nat.zero_add]
      exact B.sound _ hv r hr (fun x hx e =>
        List.mem_filter.mpr ⟨cov x hx e,by
          cases px : p x
          · rfl
          · exact (right x (cov x hx e) px e).elim⟩)
  · intro m hm
    have perm := (List.filter_append_perm p xs).filter m
    rw [List.filter_append] at perm
    apply (h _).mpr
    refine ⟨⟨_,_,A.complete m (one_side sub m p hm),
      B.complete m (one_side sub m _ hm),perm.symm⟩,?_⟩
    intro r hr c w
    have e : (xs.filter m).countP r.mem = (xs.filter m).length :=
      List.countP_eq_length.mpr (fun x hx => w x (List.mem_filter.mp hx).1)
    rw [← e]
    exact hm r hr c

end LinearMatroid.TwoFamily

namespace LinearMatroid.TwoFamily
open Offline Decision TwoExchange
open Family (Inside Whole Apart)

def EmptyOK (root : IDs) (rs : List Rule) :=
  ∀ r ∈ rs, (∀ z ∈ root, r.mem z ≠ true) → r.ok 0

theorem hierarchy {root : IDs} {rs : List Rule} (nd : root.Nodup) (ne : root ≠ [])
    (lam : Laminar root rs) (empty : EmptyOK root rs) : ∃ s, Represents root root rs s := by
  suffices h : ∀ xs : IDs, xs ⊆ root → xs.Nodup → xs ≠ [] → ∃ s, Represents root xs rs s from
    h root (List.Subset.refl _) nd ne
  intro xs sub n hx
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        obtain ⟨s,eq,h⟩ := wrap root [x] rs (.leaf x)
        have t : (labels s).Perm [x] := by rw [eq]; rfl
        refine ⟨s,t,?_,?_⟩
        · intro ys hy r hr c
          obtain ⟨_,bound⟩ := (h _).mp hy
          by_cases m : r.mem x = true
          · have w : Whole [x] r.mem := by simpa [Whole]
            have all : ys.countP r.mem = ys.length :=
              List.countP_eq_length.mpr (fun z hz => w z (t.subset (sublabels hy hz)))
            rw [all]
            exact bound r hr c w
          · have e : ∀ z ∈ root, r.mem z ≠ true := by
              intro z hz p
              have u : z = x := List.mem_singleton.mp (c z hz p)
              exact m (u ▸ p)
            have none : ys.countP r.mem = 0 :=
              List.countP_eq_zero.mpr (fun z hz => e z (sub (t.subset (sublabels hy hz))))
            rw [none]
            exact empty r hr e
        · intro m hm
          apply (h _).mpr
          constructor
          · cases e : m x <;> simp [Fits,e]
          · intro r hr c w
            have e : ([x].filter m).countP r.mem = ([x].filter m).length :=
              List.countP_eq_length.mpr (fun z hz => w z (List.mem_filter.mp hz).1)
            rw [← e]
            exact hm r hr c
      | cons y ys =>
        let ground := x::y::ys
        let a : Test := fun z => decide (z = x)
        have pos : 0 < ground.countP a :=
          List.countP_pos_iff.mpr ⟨x,by simp [ground],by simp [a]⟩
        have pr : ¬Whole ground a := by
          have nx := (List.nodup_cons.mp n).1
          intro h
          have := h y (by simp [ground])
          simp [a] at this
          simp [this] at nx
        have ok : ∀ r ∈ rs.map Rule.upper,
            Inside ground a r.mem ∨ Inside ground r.mem a ∨ Apart ground a r.mem := by
          intro r _
          by_cases b : r.mem x = true
          · exact .inl (by intro z _ e; simp [a] at e; rwa [e])
          · exact .inr (.inr (by intro z _ e; simp [a] at e; rwa [e]))
        obtain ⟨p,hp,pn,hs⟩ := Family.cut (Family.restrict lam sub) a pos pr ok
        let u := ground.filter p
        let v := ground.filter (fun z => !p z)
        have hu : 0 < u.length := by rw [List.countP_eq_length_filter] at hp; exact hp
        have hv : 0 < v.length := by
          apply List.length_pos_iff.mpr
          intro he
          apply pn
          intro z hz
          cases h : p z
          · have : z ∈ v := List.mem_filter.mpr ⟨hz,by simp [h]⟩
            rw [he] at this; contradiction
          · rfl
        have len : u.length + v.length = ground.length := by
          simpa only [List.length_append] using (List.filter_append_perm p ground).length_eq
        obtain ⟨s,A⟩ := ih u (by change u.length < ground.length; omega)
          (fun _ h => sub (List.mem_filter.mp h).1) (n.filter _) (List.length_pos_iff.mp hu)
        obtain ⟨t,B⟩ := ih v (by change v.length < ground.length; omega)
          (fun _ h => sub (List.mem_filter.mp h).1) (n.filter _) (List.length_pos_iff.mp hv)
        exact combine sub p (fun r hr => hs r.upper (List.mem_map_of_mem hr)) A B

theorem root_iff {xs ys : IDs} {rs : List Rule} :
    Active xs xs rs ys ↔ Allows rs ys :=
  ⟨fun h r hr => h r hr (fun _ hx _ => hx),fun h r hr _ => h r hr⟩

def Best (xs : IDs) (rs : List Rule) (k : Nat) (w : Weight) (a : Test) :=
  let y := xs.filter a
  Allows rs y ∧ y.length = k ∧
    ∀ b : Test, Allows rs (xs.filter b) → (xs.filter b).length = k →
      ((xs.filter b).map w).sum ≤ (y.map w).sum ∧
      ∀ t, Quota.above t ((xs.filter b).map w) ≤ Quota.above t (y.map w)

/-- No hierarchy is supplied. An arbitrary list of lower and upper
bounds may be used. The feasible witness is a proposition only. -/
theorem of_solver (C : Nat) (solve : ∀ s : Two.Tree, (Two.ids s).Nodup → Two.size s = 0 →
    Can injective (Two.Exact s) (C*(Two.ids s).length))
    (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) (lam : Laminar xs rs)
    (feasible : ∃ a : Test, Allows rs (xs.filter a) ∧ (xs.filter a).length = k) :
    ∃ c, localTo xs c ∧ depth c ≤ C*xs.length ∧ ∀ w, Best xs rs k w (execute w c) := by
  obtain ⟨a,h,e⟩ := feasible
  by_cases ne : xs = []
  · subst xs
    refine ⟨.answer a,trivial,by simp [depth],fun w => ?_⟩
    exact ⟨h,e,fun _ _ _ => ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩⟩
  have empty : EmptyOK xs rs := by
    intro r hr he
    have z : (xs.filter a).countP r.mem = 0 :=
      List.countP_eq_zero.mpr (fun x hx => he x (List.mem_filter.mp hx).1)
    rw [←z]
    exact h r hr
  obtain ⟨s,R⟩ := hierarchy nd ne lam empty
  have b : Basis s k (xs.filter a) := ⟨R.complete a (root_iff.mpr h),e⟩
  obtain ⟨c,l,d,ans⟩ := TwoCompile.of_solver C solve s k (R.perm.nodup_iff.mpr nd) ⟨_,b⟩
  rw [R.perm.length_eq] at d
  refine ⟨c,Family.local_perm R.perm l,d,fun w => ?_⟩
  specialize ans w
  have p := R.perm.filter (execute w c)
  have f := fits_perm ans.1.1 p.symm
  refine ⟨root_iff.mp (R.sound _ f),p.length_eq.symm.trans ans.1.2,fun m hm len => ?_⟩
  have alt : Basis s k (xs.filter m) := ⟨R.complete m (root_iff.mpr hm),len⟩
  have dom (t : Nat) :
      Quota.above t ((xs.filter m).map w) ≤ Quota.above t ((xs.filter (execute w c)).map w) := by
    rw [← Quota.above_perm (p.map w)]
    exact (ans.2 _ alt).2 t
  exact ⟨Quota.score_le dom,dom⟩

end LinearMatroid.TwoFamily
