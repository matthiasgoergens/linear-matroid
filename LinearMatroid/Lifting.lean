import LinearMatroid.Volume
namespace LinearMatroid.Offline
open Residual

private theorem counts (v : Weight) (t : Nat) (xs : IDs) :
    xs.countP (cheap v t) ≤ xs.countP (cheap v (t+1)) ∧
    (xs.countP (cheap v t) < xs.countP (cheap v (t+1)) ↔ ∃ x ∈ xs, v x = t) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ex : (∃ y ∈ x :: xs, v y = t) ↔ v x = t ∨ ∃ y ∈ xs, v y = t := by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [ex, ← ih.2, List.countP_cons,List.countP_cons]
    have := ih.1; clear ih ex
    by_cases a : v x < t
    · have b : v x < t+1 := by omega
      simp only [cheap,decide_eq_true_eq,a,b,ite_true]; omega
    by_cases b : v x < t+1 <;> simp only [cheap,decide_eq_true_eq,a,b,ite_true,ite_false] <;> omega

private theorem mono (v : Weight) (s : Word) (t u q p : Nat) (le : t ≤ u) (cp : q ≤ p) :
    run (cheap v t) s q ≤ run (cheap v u) s p := by
  induction s generalizing q p with
  | nil => exact cp
  | cons op s ih =>
    cases op with
    | none => exact ih _ _ (by omega)
    | some x =>
      rw [run,run]
      apply ih
      simp [cheap]; split <;> split <;> omega

def live (v : Weight) (s : Word) (x : Nat) := run (cheap v (v x+1)) s 0

theorem next_win {v : Weight} (inj : ∀ x y, v x = v y → x = y)
    (s : Word) (xs : IDs) (k x : Nat) :
    wins v (s ++ batch xs k) x ↔
      0 < live v (s ++ batch xs k) x ∧ (wins v s x ∨ x ∈ xs) := by
  have h := mono v s (v x) (v x+1) 0 0 (by omega) (by omega)
  have ⟨c,e⟩ := counts v (v x) xs
  have eq : (∃ z ∈ xs, v z = v x) ↔ x ∈ xs := by
    constructor
    · rintro ⟨z,hz,he⟩; rwa [← inj z x he]
    · exact fun hx => ⟨x,hx,rfl⟩
  rw [eq] at e
  change run (cheap v (v x)) (s ++ batch xs k) 0 < live v (s ++ batch xs k) x ↔
    0 < live v (s ++ batch xs k) x ∧ (run (cheap v (v x)) s 0 < live v s x ∨ x ∈ xs)
  simp only [live,run_append,run_batch]
  rw [← e]; omega

def scaled (l : Bool) (v : Weight) (s r : Word) :=
  ∀ t, if l then run (cheap v t) s 0 ≤ 4*run (cheap v t) r 0
       else 4*run (cheap v t) r 0 ≤ run (cheap v t) s 0

theorem advance {l : Bool} {v : Weight} {s r : Word} {b : Batch}
    (g : Good l v b.g) (h : scaled l v s r) :
    scaled l v (s ++ batch b.g.xs b.k) (r ++ batch b.g.rs (rounded l b.k)) := by
  intro t
  have e := g.scale t
  specialize h t
  cases l <;> simp [run_append,run_batch,rounded] at h e ⊢ <;> omega

def partner (l : Bool) (v : Weight) (x y : Nat) :=
  if l then v x ≤ v y else v y ≤ v x

def transfer (l : Bool) (v : Weight) (s r : Word) (x y : Nat) :=
  if l then wins v s x → wins v r y else wins v r y → wins v s x

theorem propagate {l : Bool} {v : Weight} (inj : ∀ x y, v x = v y → x = y)
    {s r : Word} {b : Batch} {x y : Nat}
    (h : scaled l v (s ++ batch b.g.xs b.k) (r ++ batch b.g.rs (rounded l b.k)))
    (e : partner l v x y)
    (ok : (x ∈ b.g.xs ∧ y ∈ b.g.rs) ∨
      (x ∉ b.g.xs ∧ y ∉ b.g.rs ∧ transfer l v s r x y)) :
    transfer l v (s ++ batch b.g.xs b.k) (r ++ batch b.g.rs (rounded l b.k)) x y := by
  unfold transfer
  rw [next_win inj, next_win inj]
  cases l
  · have a := h (v y+1)
    simp only [partner, Bool.false_eq_true, ite_false] at a e ⊢
    rintro ⟨hy,hp⟩
    have := mono v (s ++ batch b.g.xs b.k) (v y+1) (v x+1) 0 0 (by omega) (by omega)
    refine ⟨by unfold live at *; omega, ?_⟩
    rcases ok with ⟨hx,_⟩|⟨_,hn,old⟩
    · exact .inr hx
    · exact .inl (old (hp.resolve_right hn))
  · have a := h (v x+1)
    simp only [partner, ite_true] at a e ⊢
    rintro ⟨hx,hp⟩
    have := mono v (r ++ batch b.g.rs (rounded true b.k)) (v x+1) (v y+1) 0 0 (by omega) (by omega)
    refine ⟨by unfold live at *; omega, ?_⟩
    rcases ok with ⟨_,hy⟩|⟨hn,_,old⟩
    · exact .inr hy
    · exact .inl (old (hp.resolve_right hn))

private theorem snoc {motive : List Batch → Prop} (ps : List Batch) (nil : motive [])
    (step : ∀ ps b, motive ps → motive (ps ++ [b])) : motive ps := by
  rw [← List.reverse_reverse ps]
  generalize ps.reverse = bs
  induction bs with
  | nil => exact nil
  | cons b bs ih => rw [List.reverse_cons]; exact step _ b ih

theorem lift {l : Bool} {v : Weight} (inj : ∀ x y, v x = v y → x = y)
    (a : Test) (ps : List Batch) (good : ∀ b ∈ ps, Good l v b.g)
    (nd : (keys (full ps)).Nodup) :
    scaled l v (full ps) (small l ps) ∧
    ∀ x ∈ picked a ps, x ∈ keys (full ps) ∧
      ∃ y ∈ keys (small l ps), a y = !l ∧ partner l v x y ∧
        transfer l v (full ps) (small l ps) x y := by
  induction ps using snoc with
  | nil => simp [scaled,full,small,picked,run]
  | step ps b ih =>
    have g := good b (by simp)
    have eq : full (ps ++ [b]) = full ps ++ batch b.g.xs b.k := by simp [full]
    have er : small l (ps ++ [b]) = small l ps ++ batch b.g.rs (rounded l b.k) := by simp [small]
    rw [eq,keys_append,keys_batch,List.nodup_append] at nd
    obtain ⟨hs,ih⟩ := ih (fun p hp => good p (by simp [hp])) nd.1
    have next := advance (b := b) g hs
    rw [eq,er,keys_append,keys_append,keys_batch,keys_batch]
    refine ⟨next, ?_⟩
    intro x hx
    have ep : picked a (ps ++ [b]) = picked a ps ++ b.g.pick a := by simp [picked]
    rw [ep,List.mem_append] at hx
    rcases hx with hx|hx
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := ih x hx
      have sub : keys (small l ps) ⊆ keys (full ps) :=
        (sublists (l := l) (v := v) (ps := ps) (fun p hp => good p (by simp [hp])) a).1.subset
      refine ⟨List.mem_append_left _ ix,y,List.mem_append_left _ iy,ay,e,?_⟩
      apply propagate inj next e
      exact .inr ⟨fun h => nd.2.2 x ix x h rfl,
        fun h => nd.2.2 y (sub iy) y (g.sub.subset h) rfl,tr⟩
    · obtain ⟨y,iy,ay,e⟩ := g.link a x hx
      have ix := (g.part a).subset hx
      exact ⟨List.mem_append_right _ ix,y,List.mem_append_right _ iy,ay,e,
        propagate inj next e (.inl ⟨ix,iy⟩)⟩

end LinearMatroid.Offline
