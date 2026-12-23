import LinearMatroid.Residual

namespace LinearMatroid.Offline
open LinearMatroid.Residual

abbrev Worlds := (Nat → Nat) → Prop
abbrev Target := Worlds → Prop

/-- A comparison decision tree over possible inputs P, with leaves
certifying a common goal on the inputs that reach them. The index bounds
worst-case depth. -/
inductive Can : Worlds → Target → Nat → Prop where
  | leaf {P : Worlds} {goal : Target} {n} : goal P → Can P goal n
  | ask {P : Worlds} {goal : Target} {n} (x y : Nat) :
      Can (fun w => P w ∧ w x ≤ w y) goal n →
      Can (fun w => P w ∧ ¬ w x ≤ w y) goal n → Can P goal (n+1)

theorem Can.mono {P : Worlds} {goal : Target} {n m : Nat}
    (h : Can P goal n) (le : n ≤ m) : Can P goal m := by
  induction h generalizing m with
  | leaf e => exact .leaf e
  | ask x y _ _ ih it =>
    cases m with
    | zero => omega
    | succ k => exact .ask x y (ih (by omega)) (it (by omega))

theorem Can.bind {P : Worlds} {goal target : Target} {n m : Nat} (h : Can P goal n)
    (k : ∀ K : Worlds, (∀ w, K w → P w) → goal K → Can K target m) :
    Can P target (n+m) := by
  induction h with
  | leaf e => exact (k _ (fun _ hx => hx) e).mono (by omega)
  | ask x y _ _ ih it =>
    rw [Nat.add_right_comm]
    apply Can.ask x y
    · apply ih
      exact fun K sub => k K (fun w h => (sub w h).1)
    · apply it
      exact fun K sub => k K (fun w h => (sub w h).1)

private theorem queryRow (P : Worlds) (x : Nat) (ys : List Nat) :
    Can P (fun K => ∀ w v, K w → K v → ∀ y ∈ ys, w x ≤ w y ↔ v x ≤ v y) ys.length := by
  induction ys generalizing P with
  | nil => exact .leaf (by simp)
  | cons y ys ih =>
    simp only [List.length_cons]
    apply Can.ask x y
    · have h := ih (fun w => P w ∧ w x ≤ w y)
      rw [← Nat.add_zero ys.length] -- instantiate budget for bind
      apply h.bind
      intro K sub hg
      apply Can.leaf
      intro w v hw hv z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact iff_of_true (sub w hw).2 (sub v hv).2
      · exact hg w v hw hv z hz
    · have h := ih (fun w => P w ∧ ¬ w x ≤ w y)
      rw [← Nat.add_zero ys.length]
      apply h.bind
      intro K sub hg
      apply Can.leaf
      intro w v hw hv z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact iff_of_false (sub w hw).2 (sub v hv).2
      · exact hg w v hw hv z hz

private theorem queryMatrix (P : Worlds) (xs ys : List Nat) :
    Can P (fun K => ∀ w v, K w → K v → ∀ x ∈ xs, ∀ y ∈ ys, w x ≤ w y ↔ v x ≤ v y)
      (xs.length * ys.length) := by
  induction xs generalizing P with
  | nil => exact .leaf (by simp)
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (queryRow P x ys).bind
    intro K _ row
    apply (ih K).bind (m := 0)
    intro L ls rest
    apply Can.leaf
    intro w v hw hv z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact row w v (ls w hw) (ls v hv)
    · exact rest w v hw hv z hz

theorem allPairs (P : Worlds) (s : Word) :
    Can P (fun K => ∀ w v, K w → K v → ∀ x ∈ keys s, ∀ y ∈ keys s,
      w x ≤ w y ↔ v x ≤ v y) ((keys s).length ^ 2) := by
  rw [Nat.pow_two]
  exact queryMatrix P _ _

/-- Split from right to left, retaining a possibly empty initial block.
This permits arbitrarily long sequences of empty pops. -/
private theorem splitBlocks (s : Word) :
    ∃ b : Word, ∃ bs : List Word, b ++ bs.flatten = s ∧
      (keys b).length ≤ 256 ∧ (∀ c ∈ bs, (keys c).length ≤ 256) ∧
      (keys s).length = (keys b).length + 256*bs.length := by
  induction s with
  | nil => exact ⟨[],[],by simp⟩
  | cons a s ih =>
    obtain ⟨b,bs,he,le,hbs,hc⟩ := ih
    cases a with
    | none => exact ⟨none::b,bs,by simp [he,le,hc]; exact hbs⟩
    | some x =>
      by_cases full : (keys b).length = 256
      · refine ⟨[some x],b::bs,?_,?_,?_,?_⟩
        · simp [he]
        · simp
        · intro c hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact le
          · exact hbs c hm
        · simp only [keys_insert,keys_nil,List.length_cons,List.length_nil]; omega
      · refine ⟨some x::b,bs,?_,?_,hbs,?_⟩
        · simp [he]
        · simp; omega
        · simp; omega

private theorem queryBlocks (P : Worlds) (bs : List Word)
    (bd : ∀ b ∈ bs, (keys b).length ≤ 256) :
    Can P (fun K => ∀ w v, K w → K v → ∀ b ∈ bs, ∀ x ∈ keys b, ∀ y ∈ keys b,
      w x ≤ w y ↔ v x ≤ v y) (256*(keys bs.flatten).length) := by
  induction bs generalizing P with
  | nil => exact .leaf (by simp)
  | cons b bs ih =>
    rw [List.flatten_cons,keys_append,List.length_append,Nat.mul_add]
    have le : (keys b).length ^ 2 ≤ 256 * (keys b).length := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (bd b (by simp))
    apply ((allPairs P b).mono le).bind
    intro K _ row
    apply (ih K (fun c hc => bd c (by simp [hc]))).bind (m := 0)
    intro L ls rest
    apply Can.leaf
    intro w v hw hv z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact row w v (ls w hw) (ls v hv)
    · exact rest w v hw hv z hz

theorem blocks (P : Worlds) (s : Word) :
    ∃ bs : List Word, bs.flatten = s ∧ 256*bs.length ≤ (keys s).length + 256 ∧
      Can P (fun K => ∀ w v, K w → K v → ∀ b ∈ bs, ∀ x ∈ keys b, ∀ y ∈ keys b,
        w x ≤ w y ↔ v x ≤ v y) (256*(keys s).length) := by
  obtain ⟨b,bs,he,le,hbs,hc⟩ := splitBlocks s
  have hf : (b::bs).flatten = s := he
  refine ⟨b::bs,hf,?_,?_⟩
  · rw [List.length_cons]; omega
  · have tree := queryBlocks P (b::bs) (by
      intro c h
      rcases List.mem_cons.mp h with rfl|h
      · exact le
      · exact hbs c h)
    rw [hf] at tree
    exact tree

end LinearMatroid.Offline
