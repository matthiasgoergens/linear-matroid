import LinearMatroid.SwingLayers
import LinearMatroid.ScaleRepair

/-! Charge an ideal defect to the height of just one difference.
For disjoint ideals this bounds the ordinary connectivity that survives
projection onto arbitrary minors. See SWING_CUT.md. -/
namespace LinearMatroid.Swing
open Classical SwapComponents ScaleRepair
variable {α : Type} (M : Rank α) (p : α → α → Prop)
  (xs : List α)

theorem defectByHeight (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (A B : Mask α) (a : ideal p A) (b : ideal p B)
    (level : α → Nat) (h s : Nat)
    (top : ∀ x, A x → ¬ B x → level x < h)
    (rise : ∀ x y, A y → ¬ B y → ¬ B x → p x y → level x < level y)
    (bound : LayerBudget M p (fun x => A x ∧ ¬ B x) s) :
    M.r A + M.r B ≤ M.r (joinMask A B) + M.r (fun x => A x ∧ B x) + h*s := by
  let L : Nat → Mask α := fun i x => A x ∧ (B x ∨ level x < i)
  have il (i : Nat) : ideal p (L i) := by
    rintro x y xy ⟨ay,u⟩
    refine ⟨a x y xy ay,?_⟩
    by_cases bx : B x
    · exact Or.inl bx
    have by' : ¬ B y := fun v => bx (b x y xy v)
    exact Or.inr (Nat.lt_trans (rise x y ay by' bx xy) (u.resolve_left by'))
  have inv (i : Nat) : M.r (L i) + M.r B ≤
      M.r (joinMask (L i) B) + M.r (fun x => A x ∧ B x) + i*s := by
    induction i with
    | zero =>
      have start : L 0 = fun x => A x ∧ B x := by funext x; simp [L]
      have j : joinMask (L 0) B = B := by funext x; simp only [joinMask,L]; grind
      rw [j,start]; omega
    | succ i ih =>
      let J := joinMask (L i) B
      have ij : ideal p J := fun x y xy => Or.imp (il i x y xy) (b x y xy)
      let t := xs.filter fun x => decide (L (i+1) x ∧ ¬ J x)
      have d : ∀ x, x ∈ t ↔ L (i+1) x ∧ ¬ J x := by intro x; simp [t,full x]
      have m (x) (u : x ∈ t) : A x ∧ ¬ B x ∧ level x = i := by
        have := (d x).mp u
        simp only [J,joinMask,L] at this
        grind
      have anti : ∀ x y, x ∈ t → y ∈ t → ¬ p x y := by
        intro x y xt yt xy
        obtain ⟨_,bx,lx⟩ := m x xt
        obtain ⟨ay,by',ly⟩ := m y yt
        have := rise x y ay by' bx xy
        omega
      have nt : t.Nodup := nd.filter _
      obtain ⟨w,sub,eq,sw⟩ := defectWitness M (il (i+1)) ij t nt d anti
      have cap := bound w (nt.sublist sub)
        (fun x u => ⟨(m x (sub.subset u)).1,(m x (sub.subset u)).2.1⟩)
        (fun x y u v => anti x y (sub.subset u) (sub.subset v)) sw
      have un : (fun x => L (i+1) x ∨ J x) = joinMask (L (i+1)) B := by
        funext x; simp only [J,joinMask,L]; grind
      have inter : (fun x => L (i+1) x ∧ J x) = L i := by
        funext x; simp only [J,joinMask,L]; grind
      rw [un,inter] at eq
      unfold J at eq
      rw [Nat.succ_mul]
      omega
  have finish : L h = A := by
    funext x
    have := top x
    simp only [L]; grind
  simpa only [finish] using inv h

theorem parallelCut (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (A B : Mask α) (a : ideal p A) (b : ideal p B)
    (dis : ∀ x, A x → ¬ B x) (level : α → Nat) (h s : Nat)
    (top : ∀ x, A x → level x < h)
    (rise : ∀ x y, A y → p x y → level x < level y)
    (bound : LayerBudget M p A s) :
    conn M A B ≤ h*s := by
  have cap : LayerBudget M p (fun x => A x ∧ ¬ B x) s :=
    fun w nw mem => bound w nw (fun x v => (mem x v).1)
  have e := defectByHeight M p xs nd full A B a b level h s
    (fun x ax _ => top x ax) (fun x y ay _ _ => rise x y ay) cap
  have emp : (fun x => A x ∧ B x) = fun _ => False := by
    funext x; have := dis x; grind
  rw [emp,M.zero] at e
  change M.r A + M.r B - M.r (joinMask A B) ≤ h*s
  omega
end LinearMatroid.Swing
