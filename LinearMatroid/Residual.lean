import Std

/-!
Raw offline heap reduction. All pops, including unsuccessful ones, decrement
the threshold count by truncated subtraction. The forward scan never reads
a weight. To remove winners, retain every pop. To remove losers, skip a pop
for each outstanding removed insertion, as early as possible.
-/
namespace LinearMatroid.Residual

abbrev Word := List (Option Nat)
def keys (s : Word) := s.filterMap id

def run (f : Nat → Bool) (s : Word) (q : Nat := 0) : Nat :=
  match s with
  | [] => q
  | some x :: r => run f r (q + if f x then 1 else 0)
  | none :: r => run f r (q - 1)

def below (t x : Nat) := decide (x < t)

def wins (w : Nat → Nat) (s : Word) (x : Nat) : Prop :=
  run (below (w x) ∘ w) s < run (below (w x + 1) ∘ w) s

def reduce (l : Bool) (m : Nat → Bool) (s : Word) (debt : Nat := 0) : Word :=
  match s with
  | [] => []
  | some x :: r =>
    if m x then reduce l m r (debt + if l then 1 else 0)
    else some x :: reduce l m r debt
  | none :: r =>
    if debt = 0 then none :: reduce l m r 0 else reduce l m r (debt-1)

@[simp] theorem keys_nil : keys [] = [] := rfl
@[simp] theorem keys_insert (x : Nat) (s : Word) : keys (some x :: s) = x :: keys s := rfl
@[simp] theorem keys_pop (s : Word) : keys (none :: s) = keys s := rfl
@[simp] theorem keys_append (u v : Word) : keys (u ++ v) = keys u ++ keys v :=
  List.filterMap_append

theorem keys_reduce (l : Bool) (m : Nat → Bool) (s : Word) (d : Nat := 0) :
    keys (reduce l m s d) = (keys s).filter (fun x => !(m x)) := by
  induction s generalizing d with
  | nil => simp [reduce]
  | cons a s ih =>
    cases a with
    | none => rw [reduce]; split <;> simp [ih]
    | some x => cases h : m x <;> simp [reduce,h,ih]

theorem length_reduce (l : Bool) (m : Nat → Bool) (s : Word) (d : Nat := 0) :
    (reduce l m s d).length + (keys s).countP m ≤ s.length := by
  induction s generalizing d with
  | nil => simp [reduce]
  | cons a s ih =>
    cases a with
    | none =>
      rw [reduce]
      split
      · simp; have := ih 0; omega
      · simp; have := ih (d-1); omega
    | some x =>
      cases h : m x
      · simp [reduce,h]; have := ih d; omega
      · simp [reduce,h]; have := ih (d + if l then 1 else 0); omega

theorem key_count (l : Bool) (m : Nat → Bool) (s : Word) (d : Nat := 0) :
    (keys (reduce l m s d)).length + (keys s).countP m = (keys s).length := by
  rw [keys_reduce l m s d]
  generalize keys s = xs
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : m x <;> simp [h] <;> omega

theorem run_append (f : Nat → Bool) (u v : Word) (q : Nat := 0) :
    run f (u ++ v) q = run f v (run f u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => cases a <;> simp only [List.cons_append, run, ih]

theorem run_agree {f g : Nat → Bool} {s : Word}
    (h : ∀ x ∈ keys s, f x = g x) (q : Nat := 0) : run f s q = run g s q := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | none => exact ih h _
    | some x =>
      rw [keys_insert] at h
      rw [run, run, h x (by simp)]
      exact ih (fun y hy => h y (by simp [hy])) _

theorem wins_mem {w : Nat → Nat} {s : Word} {x : Nat}
    (hw : ∀ a b, w a = w b → a = b) (h : wins w s x) : x ∈ keys s := by
  apply Classical.byContradiction
  intro hn
  unfold wins at h
  have hh : run (below (w x) ∘ w) s = run (below (w x + 1) ∘ w) s := by
    apply run_agree
    intro y hy
    have : w y ≠ w x := fun he => hn (hw y x he ▸ hy)
    simp [below]; omega
  omega

private theorem slope (f : Nat → Bool) (s : Word) (q : Nat) :
    run f s (q+1) = run f s q ∨ run f s (q+1) = run f s q + 1 := by
  induction s generalizing q with
  | nil => exact .inr rfl
  | cons a s ih =>
    cases a with
    | none => cases q with
      | zero => exact .inl rfl
      | succ n => exact ih n
    | some x =>
      rw [run,run, Nat.add_right_comm]
      apply ih

private theorem slope_mono {f g : Nat → Bool} (h : ∀ x, f x = true → g x = true)
    (s : Word) {q p : Nat} (le : q ≤ p) :
    run f s q ≤ run g s p ∧
    (run f s q < run f s (q+1) → run g s p < run g s (p+1)) := by
  induction s generalizing q p with
  | nil => simp [run,le]
  | cons a s ih =>
    cases a with
    | none =>
      have h' := ih (Nat.sub_le_sub_right le 1)
      rw [run,run,run,run, Nat.add_sub_cancel, Nat.add_sub_cancel]
      refine ⟨h'.1,fun hh => ?_⟩
      have pos : 0 < q := by
        cases q with
        | zero => exact False.elim (Nat.lt_irrefl _ hh)
        | succ => omega
      rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
      simp only [Nat.add_sub_cancel]
      apply h'.2
      rwa [Nat.sub_add_cancel pos]
    | some x =>
      have hh := h x
      have h' := ih (q := q + if f x then 1 else 0) (p := p + if g x then 1 else 0)
        (by cases hf : f x <;> cases hg : g x <;> simp_all <;> omega)
      simp only [run]
      rw [Nat.add_right_comm q 1,Nat.add_right_comm p 1]
      exact h'

private def skip : Word → Word
  | [] => []
  | none :: v => v
  | some x :: v => some x :: skip v

private theorem skip_props (s : Word) :
    keys (skip s) = keys s ∧ (skip s).length ≤ s.length := by
  induction s with
  | nil => simp [skip]
  | cons a s ih => cases a <;> simp [skip,ih]

private theorem skip_run (f : Nat → Bool) (s : Word) (hs : none ∈ s) (q : Nat) :
    run f (skip s) q = run f s (q+1) := by
  induction s generalizing q with
  | nil => simp at hs
  | cons a s ih =>
    cases a with
    | none => simp [skip, run]
    | some x =>
      simp only [skip,run]
      rw [Nat.add_right_comm q 1]
      apply ih
      simpa using hs

private theorem skip_reduce (m : Nat → Bool) (s : Word) (q : Nat) :
    reduce true m (skip s) q = reduce true m s (q+1) := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | none => simp [skip,reduce]
    | some x => cases h : m x <;> simp [skip,reduce,h,ih]

private theorem no_pop (f : Nat → Bool) (s : Word) (hs : none ∉ s) (q : Nat) :
    run f s (q+1) = run f s q + 1 := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | none => simp at hs
    | some x =>
      rw [run, run,Nat.add_right_comm]
      apply ih
      simpa using hs

private def after (l : Bool) (s : Word) : Word := if l then skip s else s

private def score (w : Nat → Nat) (u v : Word) (t i : Nat) :=
  run (below t ∘ w) v (run (below t ∘ w) u + i)

private theorem score_mono (w : Nat → Nat) (u v : Word) {t r : Nat} (h : t ≤ r) :
    score w u v t 0 < score w u v t 1 → score w u v r 0 < score w u v r 1 := by
  have he : ∀ x, (below t ∘ w) x = true → (below r ∘ w) x = true := by
    simp [below]; omega
  exact (slope_mono he v (slope_mono he u (Nat.le_refl 0)).1).2

private theorem score_eq (w : Nat → Nat) (u v : Word) (x : Nat)
    (hw : ∀ a b, w a = w b → a = b) (hu : x ∉ keys u) (hv : x ∉ keys v) (i : Nat) :
    score w u v (w x) i = score w u v (w x+1) i := by
  have he : ∀ y, y ≠ x → (below (w x) ∘ w) y = (below (w x + 1) ∘ w) y := by
    intro y hy
    have : w y ≠ w x := fun h => hy (hw y x h)
    simp [below]; omega
  unfold score
  rw [run_agree (s := u) (fun y hy => he y (fun h => hu (h ▸ hy)))]
  exact run_agree (fun y hy => he y (fun h => hv (h ▸ hy))) _

private theorem score_slope (w : Nat → Nat) (u v : Word) (t : Nat) :
    score w u v t 1 = score w u v t 0 ∨ score w u v t 1 = score w u v t 0 + 1 :=
  slope _ v _

private theorem run_one (w : Nat → Nat) (l : Bool) (u v : Word) (x : Nat)
    (hw : ∀ a b, w a = w b → a = b) (hu : x ∉ keys u) (hv : x ∉ keys v)
    (h : wins w (u ++ some x :: v) x ↔ l = false) (t : Nat) :
    run (below t ∘ w) (u ++ some x :: v) =
    run (below t ∘ w) (u ++ after l v) + if (!l && below t (w x)) then 1 else 0 := by
  have eq : (score w u v (w x) 0 < score w u v (w x) 1) ↔ l = false := by
    rw [score_eq w u v x hw hu hv 1]
    unfold wins at h
    rw [run_append,run,run_append,run] at h
    simpa [below,score] using h
  rw [run_append,run,run_append]
  cases l with
  | false =>
    have inc := eq.mpr rfl
    by_cases ht : w x < t
    · have := score_mono w u v (Nat.le_of_lt ht) inc
      have he := score_slope w u v t
      have heq : score w u v t 1 = score w u v t 0 + 1 := by omega
      simpa [after,score,below,ht] using heq
    · simp [after,below,ht]
  | true =>
    have flat : ¬ score w u v (w x) 0 < score w u v (w x) 1 := by simp [eq]
    have pop : none ∈ v := by
      apply Classical.byContradiction
      intro hn
      apply flat
      unfold score
      rw [no_pop _ _ hn, Nat.add_zero]
      omega
    simp only [after, ite_true,skip_run _ v pop, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ite_false, Nat.add_zero]
    by_cases ht : w x < t
    · simp [below,ht]
    · have no := mt (score_mono w u v (Nat.le_of_not_gt ht)) flat
      have he := score_slope w u v t
      have heq : score w u v t 0 = score w u v t 1 := by omega
      simpa [score,below,ht] using heq

private theorem wins_one (w : Nat → Nat) (l : Bool) (u v : Word) (x : Nat)
    (hw : ∀ a b, w a = w b → a = b) (hu : x ∉ keys u) (hv : x ∉ keys v)
    (h : wins w (u ++ some x :: v) x ↔ l = false) (y : Nat) (hne : y ≠ x) :
    wins w (u ++ after l v) y ↔ wins w (u ++ some x :: v) y := by
  have neq : w y ≠ w x := fun e => hne (hw y x e)
  have same : below (w y + 1) (w x) = below (w y) (w x) := by
    simp [below]; omega
  unfold wins
  rw [run_one w l u v x hw hu hv h (w y),run_one w l u v x hw hu hv h (w y+1),same]
  exact Nat.add_lt_add_iff_right.symm

private theorem split_mark (m : Nat → Bool) (s : Word) :
    (∀ x ∈ keys s, m x = false) ∨
    ∃ u x v, s = u ++ some x :: v ∧ m x = true ∧ ∀ y ∈ keys u, m y = false := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases ih with ih | ⟨u,x,v,he,hm,hu⟩
    · cases a with
      | none => exact .inl ih
      | some y =>
        cases hy : m y
        · exact .inl (by simp [hy]; exact ih)
        · exact .inr ⟨[],y,s,rfl,hy,by simp⟩
    · right
      cases a with
      | none => exact ⟨none::u,x,v,by simp [he],hm,hu⟩
      | some y =>
        cases hy : m y
        · exact ⟨some y::u,x,v,by simp [he],hm,by simp [hy]; exact hu⟩
        · exact ⟨[],y,s,rfl,hy,by simp⟩

private theorem reduce_prefix (l : Bool) (m : Nat → Bool) (u v : Word)
    (h : ∀ y ∈ keys u, m y = false) :
    reduce l m (u ++ v) = u ++ reduce l m v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | none => simp [reduce,ih h]
    | some x =>
      rw [keys_insert] at h
      simp [reduce,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem reduce_one (l : Bool) (m : Nat → Bool) (u v : Word) (x : Nat)
    (hm : m x = true) (h : ∀ y ∈ keys u, m y = false) :
    reduce l m (u ++ some x :: v) = reduce l m (u ++ after l v) := by
  rw [reduce_prefix _ _ _ _ h,reduce_prefix _ _ _ _ h]
  cases l <;> simp [reduce,hm,after,skip_reduce]

private theorem keys_after (l : Bool) (s : Word) : keys (after l s) = keys s := by
  cases l <;> simp [after, (skip_props s).1]

private theorem shorter (l : Bool) (u v : Word) (x : Nat) :
    (u ++ after l v).length < (u ++ some x :: v).length := by
  have := (skip_props v).2
  cases l <;> simp [after] <;> omega

theorem run_reduce (w : Nat → Nat) (l : Bool) (m : Nat → Bool) (s : Word)
    (hw : ∀ a b, w a = w b → a = b) (hd : (keys s).Nodup)
    (h : ∀ x ∈ keys s, m x = true → (wins w s x ↔ l = false)) (t : Nat) :
    run (below t ∘ w) s = run (below t ∘ w) (reduce l m s) +
      (keys s).countP (fun x => m x && !l && below t (w x)) := by
  induction s using (measure (fun u : Word => u.length)).wf.induction with
  | h s ih =>
    rcases split_mark m s with none | ⟨u,x,v,rfl,hm,hu⟩
    · have he := reduce_prefix l m s [] none
      have hz : (keys s).countP (fun x => m x && !l && below t (w x)) = 0 :=
        List.countP_eq_zero.mpr (fun x hx => by simp [none x hx])
      simp [reduce] at he
      rw [he,hz,Nat.add_zero]
    · rw [keys_append,keys_insert,List.nodup_append,List.nodup_cons] at hd
      obtain ⟨hdu,⟨hxv,hdv⟩,hdis⟩ := hd
      have hxu : x ∉ keys u := fun he => hdis x he x (by simp) rfl
      have hh := h x (by simp) hm
      have hd' : (keys (u ++ after l v)).Nodup := by
        rw [keys_append,keys_after,List.nodup_append]
        exact ⟨hdu,hdv,fun a ha b hb => hdis a ha b (by simp [hb])⟩
      have hh' : ∀ y ∈ keys (u ++ after l v), m y = true →
          (wins w (u ++ after l v) y ↔ l = false) := by
        intro y hy my
        rw [keys_append, keys_after, List.mem_append] at hy
        have hne : y ≠ x := by
          intro he
          subst y
          exact hy.elim hxu hxv
        rw [wins_one w l u v x hw hxu hxv hh y hne]
        apply h y _ my
        simp only [keys_append,keys_insert,List.mem_append,List.mem_cons]
        exact hy.imp_right Or.inr
      have hr := ih (u ++ after l v) (shorter l u v x) hd' hh'
      rw [run_one w l u v x hw hxu hxv hh t,hr,reduce_one l m u v x hm hu]
      simp only [keys_append, keys_after, keys_insert,List.countP_append,List.countP_cons,
        hm,Bool.true_and]
      omega

theorem wins_reduce (w : Nat → Nat) (l : Bool) (m : Nat → Bool) (s : Word)
    (hw : ∀ a b, w a = w b → a = b) (hd : (keys s).Nodup)
    (h : ∀ x ∈ keys s, m x = true → (wins w s x ↔ l = false)) (x : Nat)
    (hx : m x = false) : wins w (reduce l m s) x ↔ wins w s x := by
  have he : (fun y => m y && !l && below (w x + 1) (w y)) =
      (fun y => m y && !l && below (w x) (w y)) := by
    funext y
    by_cases eq : w y = w x
    · simp [hw y x eq,hx]
    · have : below (w x + 1) (w y) = below (w x) (w y) := by simp [below]; omega
      rw [this]
  unfold wins
  rw [run_reduce w l m s hw hd h (w x),run_reduce w l m s hw hd h (w x + 1),he]
  exact Nat.add_lt_add_iff_right.symm

theorem wins_reduce_iff (w : Nat → Nat) (l : Bool) (m : Nat → Bool) (s : Word)
    (hw : ∀ a b, w a = w b → a = b) (hd : (keys s).Nodup)
    (h : ∀ x ∈ keys s, m x = true → (wins w s x ↔ l = false)) (x : Nat) :
    wins w (reduce l m s) x ↔ wins w s x ∧ m x = false := by
  cases hx : m x
  · simp [wins_reduce w l m s hw hd h x hx]
  · have hn : ¬wins w (reduce l m s) x := by
      intro hh
      have hm := wins_mem hw hh
      simp [keys_reduce,hx] at hm
    simp [hn]

end LinearMatroid.Residual
