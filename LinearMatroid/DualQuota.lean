import LinearMatroid.QuotaMinor

namespace LinearMatroid.Family
open Offline Quota Decision

def neg (a : Test) : Test := fun x => !a x

def Basis (xs : IDs) (rs : List Rule) (a : Test) :=
  Independent xs rs a ∧ ∀ b, Independent xs rs b →
    (xs.filter b).length ≤ (xs.filter a).length

def DualBest (xs : IDs) (rs : List Rule) (w : Weight) (a : Test) :=
  Basis xs rs (neg a) ∧ ∀ b, Basis xs rs (neg b) →
    ((xs.filter b).map w).sum ≤ ((xs.filter a).map w).sum ∧
    ∀ t, above t ((xs.filter b).map w) ≤ above t ((xs.filter a).map w)

/-- Reverse each comparison, keeping the weak inequality even for equal keys. -/
def flipCode : Code → Code
  | .answer a => .answer (neg a)
  | .ask x y u v => .ask y x (flipCode u) (flipCode v)

private theorem flip_spec {xs : IDs} {c : Code} (h : localTo xs c) :
    localTo xs (flipCode c) ∧ depth (flipCode c) = depth c ∧
    ∀ (w : Weight) (M : Nat), (∀ x ∈ xs, w x ≤ M) →
      execute w (flipCode c) = neg (execute (fun x => M - w x) c) := by
  induction c with
  | answer => exact ⟨trivial,rfl,fun _ _ _ => rfl⟩
  | ask x y u v iu iv =>
    obtain ⟨hx,hy,hu,hv⟩ := h
    obtain ⟨lu,du,eu⟩ := iu hu
    obtain ⟨lv,dv,ev⟩ := iv hv
    refine ⟨⟨hy,hx,lu,lv⟩,by simp [flipCode,depth,du,dv],?_⟩
    intro w M hw
    have e : M - w x ≤ M - w y ↔ w y ≤ w x := by
      have := hw x hx
      have := hw y hy
      omega
    simp only [flipCode,execute,e,eu w M hw,ev w M hw]
    split <;> rfl

private theorem reflect (xs : IDs) (w : Weight) (M t : Nat) (h : ∀ x ∈ xs, w x ≤ M) :
    above t (xs.map w) + above (M+1-t) (xs.map (fun x => M - w x)) = xs.length := by
  rw [above_filter,above_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    by_cases e : t ≤ w x
    · have d : ¬ M+1-t ≤ M-w x := by omega
      simp only [List.filter_cons,e,d,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons]; omega
    · have d : M+1-t ≤ M-w x := by omega
      simp only [List.filter_cons,e,d,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons]; omega

private theorem total (xs : IDs) (w : Weight) (a : Test) (t : Nat) :
    above t ((xs.filter a).map w) + above t ((xs.filter (neg a)).map w) =
      above t (xs.map w) := by
  unfold neg
  simpa only [List.map_append,above_append] using
    above_perm ((List.filter_append_perm a xs).map w) t

theorem complement_best {xs : IDs} {rs : List Rule} {a : Test} {w : Weight} {M : Nat}
    (hw : ∀ x ∈ xs, w x ≤ M) (h : Best xs rs (fun x => M - w x) a) :
    DualBest xs rs w (neg a) := by
  have aa : neg (neg a) = a := by funext x; simp [neg]
  have base : Basis xs rs a := ⟨h.1,fun b hb => (h.2 b hb).1⟩
  refine ⟨by rwa [aa],fun b hb => ?_⟩
  have dom (t : Nat) : above t ((xs.filter b).map w) ≤
      above t ((xs.filter (neg a)).map w) := by
    have s := (h.2 (neg b) hb.1).2.2 (M+1-t)
    have r := hb.2 a base.1
    have p := reflect (xs.filter a) w M t (fun x hx => hw x (List.mem_filter.mp hx).1)
    have q := reflect (xs.filter (neg b)) w M t (fun x hx => hw x (List.mem_filter.mp hx).1)
    have u := total xs w a t
    have v := total xs w b t
    omega
  exact ⟨score_le dom,dom⟩

theorem dual_linear (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs) :
    ∃ c, localTo xs c ∧ depth c ≤ 65536*xs.length ∧
      ∀ w, DualBest xs rs w (execute w c) := by
  obtain ⟨c,lc,d,sol⟩ := linear xs rs nd lam
  obtain ⟨f,e,h⟩ := flip_spec lc
  refine ⟨flipCode c,f,e.symm ▸ d,fun w => ?_⟩
  have hw : ∀ x ∈ xs, w x ≤ (xs.map w).sum := by
    clear lc d sol f e h nd lam
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · have := ih y hy; omega
  rw [h w _ hw]
  exact complement_best hw (sol _)

end LinearMatroid.Family
