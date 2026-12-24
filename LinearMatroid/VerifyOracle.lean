import Std

/-! A verifier on U(r,2r) returns the lightest outsider and heaviest
insider, and whether the proposed basis is correct. Candidate choices
can depend on the entire history of earlier reports. -/
namespace LinearMatroid.VerifyOracle
abbrev Bag := List Nat
abbrev Mask := Nat → Bool
abbrev Reply := Option Nat × Option Nat × Bool

def report (r : Nat) (p : Mask) (xs : Bag) : Reply :=
  (xs.find? (fun x => !p x), xs.reverse.find? p, (xs.take r).all p)

def Legal (r : Nat) (g : Bag) (p : Mask) :=
  (g.filter p).length = r ∧ (g.filter (fun x => !p x)).length = r

/-- One step of the adversary. Extend the light and heavy ends by
at most one label each, leaving the rest in arbitrary order. -/
private theorem expose (p : Mask) (xs : Bag) :
    ∃ a b ys : Bag, xs.Perm (a ++ ys ++ b) ∧ a.length ≤ 1 ∧ b.length ≤ 1 ∧
      (a.find? (fun x => !p x) ≠ none ∨ ∀ x ∈ a ++ ys ++ b, p x = true) ∧
      (b.reverse.find? p ≠ none ∨ ∀ x ∈ a ++ ys ++ b, p x = false) := by
  by_cases u : ∃ x ∈ xs, p x = false
  · obtain ⟨x,hx,fx⟩ := u
    have pm := List.perm_cons_erase hx
    by_cases v : ∃ y ∈ xs, p y = true
    · obtain ⟨y,hy,ty⟩ := v
      have ne : y ≠ x := by intro e; subst y; simp_all
      have s := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hy)
      have t : (xs.erase x).Perm ((xs.erase x).erase y ++ [y]) :=
        s.trans (List.perm_append_comm (l₁:=[y]))
      refine ⟨[x],[y],(xs.erase x).erase y,?_,by simp,by simp,.inl ?_,.inl ?_⟩
      · simpa using pm.trans (t.cons x)
      · simp [fx]
      · simp [ty]
    · refine ⟨[x],[],xs.erase x,by simpa using pm,by simp,by simp,.inl (by simp [fx]),.inr ?_⟩
      intro y hy
      have hy' : y ∈ xs := pm.symm.subset (by simpa using hy)
      cases e : p y
      · rfl
      · exact (v ⟨y,hy',e⟩).elim
  · have all : ∀ x ∈ xs, p x = true := by
      intro x hx
      cases e : p x
      · exact (u ⟨x,hx,e⟩).elim
      · rfl
    cases xs with
    | nil => exact ⟨[],[],[],by simp⟩
    | cons x xs =>
      have pm : (x::xs).Perm (xs ++ [x]) := List.perm_append_comm (l₁:=[x])
      refine ⟨[],[x],xs,by simpa using pm,by simp,by simp,.inr ?_,.inl ?_⟩
      · intro y hy; exact all _ (pm.symm.subset (by simpa using hy))
      · simp [all x (by simp)]

private theorem hit {l m h : Bag} {p : Mask} {r : Nat}
    (n : ((l ++ m ++ h).filter p).length = r) (small : h.length < r)
    (a : l.find? p ≠ none ∨ ∀ x ∈ m, p x = false) :
    l.find? p ≠ none := by
  intro e
  have z := a.resolve_left (by simp [e])
  have b := List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp e)
  have c : m.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using z)
  simp [b,c] at n
  have := List.length_filter_le p h
  omega

private theorem fixed {l m h : Bag} {p : Mask} {r : Nat}
    (a : l.find? (fun x => !p x) ≠ none) (b : h.reverse.find? p ≠ none)
    (small : l.length < r) :
    report r p (l ++ m ++ h) =
      (l.find? (fun x => !p x),h.reverse.find? p,false) := by
  have bad : l.all p = false := by
    cases e : l.all p
    · rfl
    · exact (a (List.find?_eq_none.mpr (by
        intro x hx; simp [List.all_eq_true.mp e x hx]))).elim
  have take : (l ++ m ++ h).take r = l ++ (m ++ h).take (r-l.length) := by
    rw [List.append_assoc,List.take_append,List.take_of_length_le (by omega)]
  unfold report
  rw [take,List.all_append,bad,List.append_assoc,List.find?_append,List.reverse_append,
      List.reverse_append,List.find?_append,List.find?_append]
  cases e : l.find? (fun x => !p x) <;> cases f : h.reverse.find? p <;> simp_all

abbrev Policy := List Reply → Mask

def transcript (r : Nat) (choose : Policy) (xs : Bag) : Nat → List Reply
  | 0 => []
  | q+1 =>
    let replies := transcript r choose xs q
    report r (choose replies) xs :: replies

private theorem extend_hit {a b : Bag} {p : Mask}
    (e : b.find? p ≠ none) : (a ++ b).find? p ≠ none := by
  rw [List.find?_append]
  cases a.find? p <;> simp_all

theorem adversary (r : Nat) (g : Bag) (choose : Policy)
    (ok : ∀ hist, Legal r g (choose hist)) (q : Nat) (few : q < r) :
    ∃ l m h : Bag, ∃ hist : List Reply, g.Perm (l ++ m ++ h) ∧
      l.length ≤ q ∧ h.length ≤ q ∧ (∀ a ∈ hist, a.2.2 = false) ∧
      ∀ u : Bag, m.Perm u → transcript r choose (l ++ u ++ h) q = hist := by
  induction q with
  | zero => exact ⟨[],g,[],[],by simp [transcript]⟩
  | succ q ih =>
    obtain ⟨l,m,h,hist,pm,lq,hq,bad,same⟩ := ih (by omega)
    let p := choose hist
    let out : Mask := fun x => !p x
    obtain ⟨a,b,ys,t,al,bl,low,high⟩ := expose p m
    have repl (u : Bag) (v : ys.Perm u) : m.Perm (a ++ u ++ b) :=
      t.trans ((v.append_left a).append_right b)
    have perm : g.Perm ((l ++ a) ++ ys ++ (b ++ h)) := by
      simpa [List.append_assoc] using pm.trans ((t.append_left l).append_right h)
    have left : (l ++ a).length ≤ q+1 := by simp; omega
    have right : (b ++ h).length ≤ q+1 := by simp; omega
    have x : (l ++ a).find? out ≠ none := by
      apply hit (m:=ys) (h:=b++h) (r:=r) _ (by omega)
      · rcases low with e|e
        · exact .inl (extend_hit e)
        exact .inr (fun z hz => by simp [out,e z (by simp [hz])])
      · rw [←(perm.filter out).length_eq]; exact (ok hist).2
    have y : (b ++ h).reverse.find? p ≠ none := by
      apply hit (m:=ys.reverse) (h:=(l++a).reverse) (r:=r) _ (by simp; omega)
      · rcases high with e|e
        · rw [List.reverse_append]; exact .inl (extend_hit e)
        exact .inr (fun z hz => e z (by simp [List.mem_reverse.mp hz]))
      · have rev := perm.trans (List.reverse_perm _).symm
        have rr : g.Perm ((b++h).reverse ++ ys.reverse ++ (l++a).reverse) := by simpa only [List.reverse_append,List.append_assoc] using rev
        rw [←(rr.filter p).length_eq]; exact (ok hist).1
    refine ⟨l++a,ys,b++h,((l++a).find? out,(b++h).reverse.find? p,false)::hist,
      perm,left,right,by simp only [List.forall_mem_cons]; exact ⟨trivial,bad⟩,?_⟩
    intro u v
    have prev := same _ (repl u v)
    simp only [List.append_assoc] at prev
    have e : transcript r choose (l ++ a ++ u ++ (b ++ h)) q = hist := by
      simpa only [List.append_assoc] using prev
    rw [transcript,e]
    exact congrArg (· :: hist) (fixed x y (by omega))

/-- Every label in the unexposed middle can occupy either side of
the median cut in completions giving the very same reports. -/
theorem ambiguous {l m h : Bag} {r x : Nat} (nd : (l++m++h).Nodup)
    (len : (l++m++h).length = 2*r) (lo : l.length < r) (hi : h.length < r)
    (hx : x ∈ m) :
    ∃ u v : Bag, m.Perm u ∧ m.Perm v ∧ x ∈ (l++u++h).take r ∧
      x ∉ (l++v++h).take r := by
  have p := List.perm_cons_erase hx
  let t := m.erase x
  have y : m.Perm (t ++ [x]) := p.trans (List.perm_append_comm (l₁:=[x]))
  have z := (y.append_left l).append_right h
  have d := z.nodup_iff.mp nd
  have n := len.symm.trans z.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at n
  refine ⟨x::t,t++[x],p,y,?_,?_⟩
  · rw [List.append_assoc,List.take_append]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r-l.length ≠ 0 by omega)
    simp [hk]
  · rw [←List.append_assoc, List.append_assoc (l++t)] at d ⊢
    rw [List.take_append_of_le_length (by simp; omega : r ≤ (l++t).length)]
    intro u
    exact (List.nodup_append.mp d).2.2 x (List.mem_of_mem_take u) x (by simp) rfl

theorem lower (r : Nat) (g : Bag) (nd : g.Nodup) (len : g.length = 2*r)
    (choose : Policy) (ok : ∀ hist, Legal r g (choose hist)) (q : Nat) (few : q < r) :
    ∃ m : Bag, ∃ hist : List Reply, m.Nodup ∧ 2*r ≤ m.length + 2*q ∧
      (∀ a ∈ hist, a.2.2 = false) ∧ ∀ x ∈ m,
        ∃ u v, g.Perm u ∧ g.Perm v ∧ transcript r choose u q = hist ∧
          transcript r choose v q = hist ∧ x ∈ u.take r ∧ x ∉ v.take r := by
  obtain ⟨l,m,h,hist,pm,a,b,bad,same⟩ := adversary r g choose ok q few
  have d := pm.nodup_iff.mp nd
  have n := pm.length_eq.symm.trans len
  refine ⟨m,hist,(List.nodup_append.mp (List.nodup_append.mp d).1).2.1,
    by simp only [List.length_append] at n; omega,bad,?_⟩
  intro x hx
  obtain ⟨u,v,i,j,w,z⟩ := ambiguous d n (by omega) (by omega) hx
  exact ⟨_,_,pm.trans ((i.append_left l).append_right h),
    pm.trans ((j.append_left l).append_right h),same u i,same v j,w,z⟩

end LinearMatroid.VerifyOracle
