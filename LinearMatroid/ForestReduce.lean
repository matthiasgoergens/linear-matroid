import LinearMatroid.Forest

/-!
Cut a tree at one insertion. A path records the joins and pops from
the insertion to the root. Its transfer function has a monotone discrete
derivative in the threshold. Removing a lost insertion and skipping the
first pop along this path cancels its effect at *every* threshold.
-/
namespace LinearMatroid.Forest
open Offline Residual

private inductive Path where
  | hole (a : Tree)
  | join (c : Path) (b : Tree)
  | pop (c : Path)

private def Path.rest : Path → Tree
  | .hole a => a
  | .join c b => .join c.rest b
  | .pop c => .pop c.rest

private def Path.hasPop : Path → Bool
  | .hole _ => false
  | .join c _ => c.hasPop
  | .pop _ => true

private def Path.skip : Path → Tree
  | .hole a => a
  | .join c b => .join c.skip b
  | .pop c => if c.hasPop then .pop c.skip else c.rest

private def Path.out (f : Test) (q : Nat) : Path → Nat
  | .hole a => eval f a + q
  | .join c b => c.out f q + eval f b
  | .pop c => c.out f q - 1

private theorem cut {s : Tree} {x : Nat} (hx : x ∈ ids s) :
    ∃ c : Path, (ids s).Perm (x :: ids c.rest) ∧
      ∀ f, eval f s = c.out f (if f x then 1 else 0) := by
  induction s with
  | nil => simp [ids] at hx
  | push a y ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.hole a,.refl _,fun _ => rfl⟩
    obtain ⟨c,hp,he⟩ := ih hx
    refine ⟨.join c (.push .nil y),?_,?_⟩
    · simp only [ids, Path.rest]
      apply (hp.cons y).trans
      apply (List.Perm.swap _ _ _).trans
      apply List.Perm.cons
      change ([y] ++ ids c.rest).Perm _
      exact List.perm_append_comm
    · intro f
      simp [eval,Path.out,he]
  | pop a ih =>
    obtain ⟨c,hp,he⟩ := ih hx
    exact ⟨.pop c,hp,fun f => by simp [eval,Path.out,he]⟩
  | join a b ia ib =>
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c,hp,he⟩ := ia hx
      exact ⟨.join c b,hp.append_right _,fun f => by simp [eval,Path.out,he]⟩
    · obtain ⟨c,hp,he⟩ := ib hx
      refine ⟨.join c a,List.perm_append_comm.trans (hp.append_right _),?_⟩
      intro f
      simp [eval,Path.out,he,Nat.add_comm]

private theorem rest_eval (c : Path) (f : Test) : eval f c.rest = c.out f 0 := by
  induction c <;> simp_all [eval,Path.rest,Path.out]

private theorem rest_ids (c : Path) : ids c.skip = ids c.rest := by
  induction c with
  | hole => rfl
  | join c b ih => simp [Path.skip,Path.rest,ids,ih]
  | pop c ih => cases h : c.hasPop <;> simp [Path.skip,Path.rest,ids,ih,h]

private theorem no_pop (c : Path) (h : c.hasPop = false) (f : Test) :
    c.out f 1 = c.out f 0 + 1 := by
  induction c with
  | hole => simp [Path.out]
  | join c b ih => rw [Path.out,Path.out,ih h]; omega
  | pop => contradiction

private theorem skip_eval (c : Path) (f : Test) (h : c.hasPop = true) :
    eval f c.skip = c.out f 1 := by
  induction c with
  | hole => contradiction
  | join c b ih => simp [eval,Path.out,Path.skip,ih h]
  | pop c ih =>
    cases e : c.hasPop with
    | true => simp [eval,Path.out,Path.skip,e,ih e]
    | false =>
      simp [Path.out, Path.skip,e,no_pop c e,rest_eval]

private theorem eval_le {f g : Test} (h : ∀ x, f x = true → g x = true) (s : Tree) :
    eval f s ≤ eval g s := by
  induction s with
  | nil => exact Nat.le_refl _
  | join a b ia ib => exact Nat.add_le_add ia ib
  | pop a ia => exact Nat.sub_le_sub_right ia _
  | push a x ia =>
    rw [eval,eval]
    apply Nat.add_le_add ia
    cases hf : f x
    · simp
    · simp [h x hf]

private theorem eval_eq {f g : Test} (s : Tree) (h : ∀ x ∈ ids s, f x = g x) :
    eval f s = eval g s := by
  induction s with
  | nil => rfl
  | pop a ih => simp [eval,ih h]
  | join a b ia ib =>
    rw [eval,eval,ia (fun x hx => h x (List.mem_append_left _ hx)),
      ib (fun x hx => h x (List.mem_append_right _ hx))]
  | push a x ih =>
    rw [eval,eval,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),h x (by simp [ids])]

private theorem out_eq {f g : Test} (c : Path) (h : ∀ x ∈ ids c.rest, f x = g x)
    (q : Nat) : c.out f q = c.out g q := by
  induction c with
  | hole a => simp [Path.out, eval_eq a h]
  | pop c ih => simp [Path.out, ih h]
  | join c b ih =>
    rw [Path.out, Path.out, ih (fun x hx => h x (List.mem_append_left _ hx)),
      eval_eq b (fun x hx => h x (List.mem_append_right _ hx))]

private theorem slope (c : Path) (f : Test) :
    c.out f 1 = c.out f 0 ∨ c.out f 1 = c.out f 0 + 1 := by
  induction c with
  | hole => exact .inr rfl
  | join c b ih => simp only [Path.out]; omega
  | pop c ih => simp only [Path.out]; omega

private theorem slope_mono (c : Path) {f g : Test} (h : ∀ x, f x = true → g x = true) :
    c.out f 0 ≤ c.out g 0 ∧ (c.out f 0 < c.out f 1 → c.out g 0 < c.out g 1) := by
  induction c with
  | hole a => have := eval_le h a; simp only [Path.out]; omega
  | join c b ih => have := eval_le h b; simp only [Path.out]; omega
  | pop c ih => have := slope c f; simp only [Path.out]; omega

private theorem one (s : Tree) (l : Bool) (x : Nat) (hx : x ∈ ids s)
    (nd : (ids s).Nodup) :
    ∃ u : Tree, (ids s).Perm (x :: ids u) ∧ ∀ v, injective v →
      (won v s x ↔ l = false) → ∀ y, y ≠ x → (won v u y ↔ won v s y) := by
  obtain ⟨c,hp,he⟩ := cut hx
  have nx := (List.nodup_cons.mp (hp.nodup_iff.mp nd)).1
  let u := if l then c.skip else c.rest
  have hu : ids u = ids c.rest := by simp [u]; split <;> simp [rest_ids]
  refine ⟨u,by rw [hu]; exact hp,?_⟩
  intro v hv h
  have eq : ∀ z ∈ ids c.rest, cheap v (v x) z = cheap v (v x + 1) z := by
    intro z hz
    have : v z ≠ v x := fun ee => nx (hv z x ee ▸ hz)
    simp [cheap]; omega
  have flag : (c.out (cheap v (v x)) 0 < c.out (cheap v (v x)) 1) ↔ l = false := by
    rw [out_eq c eq 1]
    unfold won at h
    rw [he,he] at h
    simpa [cheap] using h
  have mon : ∀ a b, a ≤ b → ∀ z, cheap v a z = true → cheap v b z = true := by
    simp [cheap]; omega
  have hr (t : Nat) : eval (cheap v t) s = eval (cheap v t) u +
      if !l && cheap v t x then 1 else 0 := by
    have sl := slope c (cheap v t)
    rw [he]
    unfold u
    cases l with
    | false =>
      simp only [Bool.false_eq_true,ite_false,rest_eval,Bool.not_false,Bool.true_and]
      by_cases ht : v x < t
      · have := (slope_mono c (mon _ _ (Nat.le_of_lt ht))).2 (flag.mpr rfl)
        rw [ite_eq_left (show cheap v t x = true from decide_eq_true ht)]
        omega
      · simp [cheap,ht]
    | true =>
      have flat : ¬ c.out (cheap v (v x)) 0 < c.out (cheap v (v x)) 1 := by simp [flag]
      have pop : c.hasPop = true := by
        cases e : c.hasPop
        · rw [no_pop c e] at flat; omega
        · rfl
      simp only [ite_true,skip_eval c _ pop,Bool.not_true,Bool.false_and,
        Bool.false_eq_true,ite_false,Nat.add_zero]
      by_cases ht : v x < t
      · simp [cheap,ht]
      · have no := mt (slope_mono c (mon _ _ (Nat.le_of_not_gt ht))).2 flat
        rw [ite_eq_right (show ¬ cheap v t x = true by simp [cheap,ht])]
        omega
  intro y hy
  have hneq : v x ≠ v y := fun hxy => hy (hv _ _ hxy.symm)
  have hc : cheap v (v y + 1) x = cheap v (v y) x := by simp [cheap]; omega
  unfold won
  rw [hr,hr,hc]
  exact Nat.add_lt_add_iff_right.symm

theorem reduction (s : Tree) (l : Bool) (m : Test) (nd : (ids s).Nodup) :
    ∃ t : Tree, (ids t).Perm ((ids s).filter (fun x => !(m x))) ∧
      ∀ v, injective v →
        (∀ x ∈ ids s, m x = true → (won v s x ↔ l = false)) →
        ∀ x, m x = false → (won v t x ↔ won v s x) := by
  induction s using (measure (fun s => (ids s).length)).wf.induction with
  | h s ih =>
    by_cases found : ∃ x ∈ ids s, m x = true
    · obtain ⟨x,hx,mx⟩ := found
      obtain ⟨u,hp,transfer⟩ := one s l x hx nd
      obtain ⟨nx,und⟩ := List.nodup_cons.mp (hp.nodup_iff.mp nd)
      have dec : (ids u).length < (ids s).length := by rw [hp.length_eq]; simp
      obtain ⟨t,pt,recH⟩ := ih u dec und
      refine ⟨t,?_,?_⟩
      · apply pt.trans
        have p := hp.symm.filter (fun x => !(m x))
        simpa [mx] using p
      intro v hv valid y my
      have tr := transfer v hv (valid x hx mx)
      have rem : ∀ z ∈ ids u, m z = true → (won v u z ↔ l = false) := by
        intro z hz mz
        rw [tr z (fun h => nx (h ▸ hz))]
        exact valid z (hp.symm.subset (List.mem_cons_of_mem _ hz)) mz
      exact (recH v hv rem y my).trans (tr y (by intro h; subst y; simp [mx] at my))
    · refine ⟨s, ?_,fun _ _ _ _ _ => Iff.rfl⟩
      have hf : (ids s).filter (fun x => !(m x)) = ids s := by
        apply List.filter_eq_self.mpr
        intro x hx
        have : m x ≠ true := fun h => found ⟨x,hx,h⟩
        simp [this]
      rw [hf]

end LinearMatroid.Forest
