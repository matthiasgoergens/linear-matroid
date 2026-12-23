import LinearMatroid.PacketSolve

/-! From an arbitrary list of upper quotas to a hierarchy. Only the
unweighted set system is used to choose the decomposition. -/
namespace LinearMatroid.Family
open Offline Quota Decision

structure Rule where
  mem : Test
  cap : Nat

def Inside (xs : IDs) (a b : Test) :=
  ∀ x ∈ xs, a x = true → b x = true

def Apart (xs : IDs) (a b : Test) :=
  ∀ x ∈ xs, a x = true → b x ≠ true

def Laminar (xs : IDs) (rs : List Rule) :=
  ∀ a ∈ rs, ∀ b ∈ rs,
    Inside xs a.mem b.mem ∨ Inside xs b.mem a.mem ∨ Apart xs a.mem b.mem

def Allows (rs : List Rule) (ys : IDs) :=
  ∀ r ∈ rs, ys.countP r.mem ≤ r.cap

def Whole (xs : IDs) (a : Test) := ∀ x ∈ xs, a x = true

theorem restrict {xs ys : IDs} {rs : List Rule} (h : Laminar xs rs) (sub : ys ⊆ xs) :
    Laminar ys rs := by
  intro a ha b hb
  rcases h a ha b hb with w|w|w
  · exact .inl (fun x hx => w x (sub hx))
  · exact .inr (.inl (fun x hx => w x (sub hx)))
  · exact .inr (.inr (fun x hx => w x (sub hx)))

private theorem strict_count {xs : IDs} {a b : Test} (sub : Inside xs a b)
    (strict : ¬ Inside xs b a) : xs.countP a < xs.countP b := by
  induction xs with
  | nil => exact (strict (by simp [Inside])).elim
  | cons x xs ih =>
    have h : Inside xs a b := fun y hy => sub y (by simp [hy])
    by_cases r : Inside xs b a
    · have eq : xs.countP a = xs.countP b :=
        List.countP_congr (fun y hy => ⟨h y hy,r y hy⟩)
      have bx : b x = true := by
        apply Classical.byContradiction; intro e
        apply strict; intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact fun z => (e z).elim
        · exact r y hy
      have ax : a x ≠ true := by
        intro e
        apply strict; intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact fun _ => e
        · exact r y hy
      rw [List.countP_cons,List.countP_cons,eq]
      simp [ax,bx]
    · specialize ih h r
      have hx := sub x (by simp)
      rw [List.countP_cons,List.countP_cons]
      split <;> split <;> first | omega | grind

/-- Grow a proper nonempty cut until it no longer crosses any
proper constraint. A singleton works as the starting cut. -/
theorem cut {xs : IDs} {rs : List Rule} (h : Laminar xs rs)
    (a : Test) (pos : 0 < xs.countP a) (proper : ¬ Whole xs a)
    (ok : ∀ r ∈ rs, Inside xs a r.mem ∨ Inside xs r.mem a ∨ Apart xs a r.mem) :
    ∃ p : Test, 0 < xs.countP p ∧ ¬ Whole xs p ∧
      ∀ r ∈ rs, Whole xs r.mem ∨ Inside xs r.mem p ∨ Apart xs p r.mem := by
  classical
  induction a using (measure (fun p => xs.length - xs.countP p)).wf.induction with
  | h a ih =>
    by_cases done : ∀ r ∈ rs, Whole xs r.mem ∨ Inside xs r.mem a ∨ Apart xs a r.mem
    · exact ⟨a,pos,proper,done⟩
    apply Classical.byContradiction
    intro fail
    apply done
    intro r hr
    by_cases w : Whole xs r.mem
    · exact .inl w
    by_cases b : Inside xs r.mem a
    · exact .inr (.inl b)
    rcases ok r hr with u|u|u
    · have lt := strict_count u b
      have := List.countP_le_length (l:=xs) (p:=r.mem)
      exact (fail (ih r.mem (by change xs.length - xs.countP r.mem < xs.length - xs.countP a; omega)
        (by omega) w (h r hr))).elim
    · contradiction
    · exact .inr (.inr u)

private theorem bound (xs : IDs) (rs : List Rule) :
    ∃ k, ∀ n ≤ xs.length, (n ≤ k ↔ ∀ r ∈ rs, Whole xs r.mem → n ≤ r.cap) := by
  classical
  induction rs with
  | nil => exact ⟨xs.length,fun n hn => by simp [hn]⟩
  | cons r rs ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨if Whole xs r.mem then min k r.cap else k,fun n hn => ?_⟩
    by_cases hr : Whole xs r.mem <;> simp [hr,h n hn,show (n ≤ min k r.cap) ↔ n ≤ k ∧ n ≤ r.cap by omega,and_comm]

private theorem allowed_perm {rs : List Rule} {xs ys : IDs} (perm : xs.Perm ys) :
    Allows rs xs ↔ Allows rs ys := by
  unfold Allows
  simp only [perm.countP_eq]

private theorem subset_labels {s : Hierarchy} {xs : IDs} (h : Feasible s xs) : xs ⊆ labels s := by
  induction s generalizing xs with
  | leaf x => rcases h with rfl|rfl <;> simp [labels]
  | cap k s ih => exact ih h.1
  | join a b ia ib =>
    obtain ⟨u,v,hu,hv,perm⟩ := h
    intro x hx
    rcases List.mem_append.mp (perm.subset hx) with e|e
    · exact List.mem_append_left _ (ia hu e)
    · exact List.mem_append_right _ (ib hv e)

structure Represents (xs : IDs) (rs : List Rule) (s : Hierarchy) : Prop where
  all : (labels s).Perm xs
  sound : ∀ ys, Feasible s ys → Allows rs ys
  complete : ∀ a : Test, Allows rs (xs.filter a) → Feasible s (xs.filter a)

private theorem combine {xs : IDs} {rs : List Rule} (p : Test)
    (split : ∀ r ∈ rs, Whole xs r.mem ∨ Inside xs r.mem p ∨ Apart xs p r.mem)
    {a b : Hierarchy} (A : Represents (xs.filter p) rs a)
    (B : Represents (xs.filter (fun x => !p x)) rs b) :
    ∃ s, Represents xs rs s := by
  obtain ⟨k,hk⟩ := bound xs rs
  let t := Hierarchy.join a b
  have pe : (labels t).Perm xs := (A.all.append B.all).trans (List.filter_append_perm p xs)
  refine ⟨.cap k t,pe,?_,?_⟩
  · intro ys hy
    obtain ⟨ht,hk'⟩ := hy
    obtain ⟨u,v,hu,hv,hp⟩ := ht
    apply (allowed_perm hp).mpr
    intro r hr
    have il : u ⊆ xs.filter p := fun _ hx => A.all.subset (subset_labels hu hx)
    have ir : v ⊆ xs.filter (fun x => !p x) := fun _ hx => B.all.subset (subset_labels hv hx)
    rcases split r hr with w|left|right
    · have size : (u++v).length ≤ k := hp.length_eq ▸ hk'
      by_cases small : (u++v).length ≤ xs.length
      · exact Nat.le_trans List.countP_le_length ((hk _ small).mp size r hr w)
      · have le (s : Hierarchy) (z : IDs) (h : Feasible s z) : z.length ≤ (labels s).length := by
          induction s generalizing z with
          | leaf x => rcases h with rfl|rfl <;> simp [labels]
          | cap _ _ ih => exact ih _ h.1
          | join _ _ ia ib =>
            obtain ⟨i,j,hi,hj,e⟩ := h
            rw [labels,e.length_eq,List.length_append,List.length_append]
            exact Nat.add_le_add (ia _ hi) (ib _ hj)
        exact (small (Nat.le_trans (le t _ ⟨u,v,hu,hv,.refl _⟩)
          (Nat.le_of_eq pe.length_eq))).elim
    · have z : v.countP r.mem = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx hrx
        have ⟨ix,nx⟩ := List.mem_filter.mp (ir hx)
        simp [left x ix hrx] at nx
      rw [List.countP_append,z,Nat.add_zero]
      exact A.sound u hu r hr
    · have z : u.countP r.mem = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have ⟨ix,px⟩ := List.mem_filter.mp (il hx)
        exact right x ix px
      rw [List.countP_append,z,Nat.zero_add]
      exact B.sound v hv r hr
  · intro mask hm
    have perm := (List.filter_append_perm p xs).filter mask
    rw [List.filter_append] at perm
    have ok := (allowed_perm perm).mpr hm
    constructor
    · refine ⟨_,_,A.complete mask ?_, B.complete mask ?_,perm.symm⟩
      · intro r hr
        exact Nat.le_trans (List.sublist_append_left _ _).countP_le (ok r hr)
      · intro r hr
        exact Nat.le_trans (List.sublist_append_right _ _).countP_le (ok r hr)
    · apply (hk _ (List.length_filter_le _ _)).mpr
      intro r hr w
      have e : (xs.filter mask).countP r.mem = (xs.filter mask).length :=
        List.countP_eq_length.mpr (fun x hx => w x (List.mem_filter.mp hx).1)
      rw [← e]
      exact hm _ hr

theorem hierarchy (xs : IDs) (rs : List Rule) (nd : xs.Nodup)
    (ne : xs ≠ []) (lam : Laminar xs rs) : ∃ s, Represents xs rs s := by
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        obtain ⟨k,hk⟩ := bound [x] rs
        refine ⟨.cap k (.leaf x),.refl _,?_,?_⟩
        · intro ys hy
          obtain ⟨h,le⟩ := hy
          rcases h with rfl|rfl
          · simp [Allows]
          intro r hr
          by_cases w : r.mem x = true
          · have z := (hk 1 (by simp)).mp le r hr (by simpa [Whole])
            simpa [w] using z
          · simp [w]
        · intro m hm
          constructor
          · cases hx : m x <;> simp [Fits,hx]
          · apply (hk _ (List.length_filter_le _ _)).mpr
            intro r hr w
            have h := hm r hr
            have := w x (by simp)
            cases hx : m x <;> simp_all
      | cons y ys =>
        let ground := x::y::ys
        let a : Test := fun z => decide (z = x)
        have pos : 0 < ground.countP a := List.countP_pos_iff.mpr ⟨x,by simp [ground],by simp [a]⟩
        have pr : ¬Whole ground a := by
          have nx := (List.nodup_cons.mp nd).1
          intro h
          have := h y (by simp [ground])
          simp [a] at this
          simp [this] at nx
        have ok : ∀ r ∈ rs, Inside ground a r.mem ∨ Inside ground r.mem a ∨ Apart ground a r.mem := by
          intro r _
          by_cases b : r.mem x = true
          · exact .inl (by intro z _ e; simp [a] at e; rwa [e])
          · exact .inr (.inr (by intro z _ e; simp [a] at e; rwa [e]))
        obtain ⟨p,hp,pn,hs⟩ := cut lam a pos pr ok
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
          (nd.filter _) (List.length_pos_iff.mp hu) (restrict lam List.filter_sublist.subset)
        obtain ⟨t,B⟩ := ih v (by change v.length < ground.length; omega)
          (nd.filter _) (List.length_pos_iff.mp hv) (restrict lam List.filter_sublist.subset)
        exact combine p hs A B

end LinearMatroid.Family

namespace LinearMatroid.Family
open Offline Quota Decision

def Best (xs : IDs) (rs : List Rule) (w : Weight) (a : Test) :=
  let chosen := xs.filter a
  Allows rs chosen ∧ ∀ b : Test, Allows rs (xs.filter b) →
    (xs.filter b).length ≤ chosen.length ∧
    ((xs.filter b).map w).sum ≤ (chosen.map w).sum ∧
    ∀ t, above t ((xs.filter b).map w) ≤ above t (chosen.map w)

theorem local_perm {xs ys : IDs} (p : xs.Perm ys) {c : Code}
    (h : localTo xs c) : localTo ys c := by
  induction c with
  | answer => trivial
  | ask x y _ _ left right =>
    exact ⟨p.subset h.1,p.subset h.2.1,left h.2.2.1,right h.2.2.2⟩

theorem Represents.best {xs : IDs} {rs : List Rule} {s : Hierarchy}
    (r : Represents xs rs s) {w : Weight} {a : Test}
    (h : Optimal s w ((labels s).filter a)) : Best xs rs w a := by
  have p := r.all.filter a
  have chosen := fits_perm h.1 p.symm
  refine ⟨r.sound _ chosen, fun b hb => ?_⟩
  have rival := r.complete b hb
  have le := h.2 _ rival
  have dom (t : Nat) :
      above t ((xs.filter b).map w) ≤ above t ((xs.filter a).map w) := by
    rw [← above_perm (p.map w)]
    exact le.2.2 t
  exact ⟨Nat.le_trans le.1 (Nat.le_of_eq p.length_eq), score_le dom, dom⟩

theorem via_hierarchy (C : Nat) (solve : ∀ s : Hierarchy, (labels s).Nodup →
      ∃ c, localTo (labels s) c ∧ depth c ≤ C*(labels s).length ∧
        ∀ w, Optimal s w ((labels s).filter (execute w c)))
    (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs) :
    ∃ c, localTo xs c ∧ depth c ≤ C*xs.length ∧ ∀ w, Best xs rs w (execute w c) := by
  by_cases ne : xs = []
  · subst xs
    exact ⟨.answer (fun _ => false),trivial,by simp [depth],by simp [Best,Allows]⟩
  obtain ⟨s,r⟩ := hierarchy xs rs nd ne lam
  obtain ⟨c,h,d,opt⟩ := solve s (r.all.nodup_iff.mpr nd)
  rw [r.all.length_eq] at d
  exact ⟨c,local_perm r.all h,d,fun w => r.best (opt w)⟩

/-- No tree is part of the input. The hypotheses concern only the labels
and the pairwise relation between the quota domains on those labels. -/
theorem linear (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs) :
    ∃ c, localTo xs c ∧ depth c ≤ 65536*xs.length ∧
      ∀ w, Best xs rs w (execute w c) :=
  via_hierarchy _ Decision.laminar xs rs nd lam

theorem packets (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs) :
    ∃ c, localTo xs c ∧ depth c ≤ 12585600*xs.length ∧
      ∀ w, Best xs rs w (execute w c) :=
  via_hierarchy _ Decision.packet_laminar xs rs nd lam

end LinearMatroid.Family
