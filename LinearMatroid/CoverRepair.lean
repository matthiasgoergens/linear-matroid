import LinearMatroid.PrefixRepair
import LinearMatroid.ConeSplit

/-! Prefix gain using only certificate rows, and accounting for repeated
maximal matchings against a fixed comparison cover in hindsight. -/
namespace LinearMatroid.CoverRepair
open ConeSplit PrefixRepair
variable {α : Type} {P F : α → α → Prop} {B S : Mask α}

/-- Every deficient ideal has a crossing among the new Hasse edges.
Nominations need only see the fundamental exchanges on S. -/
theorem coreGain (c : Core P F B S) (U : Mask α)
    (ideal : ∀ a b, P a b → U b → U a)
    (gap : ∃ x y, Path P F x y ∧ ¬ U x ∧ U y)
    (f : α → α) (rows : List α)
    (offers : ∀ a b, F a b → U b → U (f a))
    (cheap : ∀ a ∈ rows, U a → U (f a))
    (heavy : ∀ a, B a ∧ S a → ∃ v ∈ rows, f v = f a ∧ (U v → U a)) :
    hits U rows < hits U (rows.map f) := by
  obtain ⟨x,y,p,n,u⟩ := gap
  obtain ⟨a,b,_,e,l,r⟩ := cross c U ideal p n u
  obtain ⟨i,j,_⟩ := c.ends a b e
  exact gain U (fun a => B a ∧ S a) f rows cheap heavy ⟨a,⟨i,j⟩,l,offers a b e r⟩

/-- With no off-diagonal exchanges, each inserted label has a private
hyperplane, so all insertions over the retained set raise rank. -/
theorem diagonal (M : Rank α) (C : Mask α) (xs : List α) (nd : xs.Nodup)
    (witness : ∀ x ∈ xs, ∃ H : Mask α, Sub C H ∧
      (∀ y ∈ xs, y ≠ x → H y) ∧ M.r H < M.r (add x H)) :
    M.r (LocalOrder.pool C allItems xs) = M.r C + xs.length := by
  induction xs with
  | nil =>
    rw [show LocalOrder.pool C allItems [] = C by funext; simp [LocalOrder.pool,seen]]
    simp
  | cons x t ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail (by
      intro y hy
      obtain ⟨K,u,v,w⟩ := witness y (List.mem_cons_of_mem _ hy)
      exact ⟨K,u,fun z hz => v z (List.mem_cons_of_mem _ hz),w⟩)
    obtain ⟨H,sub,others,inc⟩ := witness x (by simp)
    have le : Sub (LocalOrder.pool C allItems t) H := by
      rintro y (yc|⟨mem,_⟩)
      · exact sub y yc
      exact others y (List.mem_cons_of_mem _ mem) (fun e => fresh (e ▸ mem))
    have := Rank.smaller le inc
    have := M.step x (LocalOrder.pool C allItems t)
    rw [show LocalOrder.pool C allItems (x::t) = add x (LocalOrder.pool C allItems t) by
      funext; simp [LocalOrder.pool,seen,allItems,add,or_left_comm],List.length_cons]
    omega

/-- One charge per matching edge, assigned to an endpoint in the
hindsight cover. Within a round the charged endpoints are distinct. -/
theorem account [DecidableEq α] (budget : α → Nat) (cover : List α)
    (charges : List α) (mem : ∀ x ∈ charges, x ∈ cover)
    (cap : ∀ x ∈ cover, charges.count x ≤ budget x) :
    charges.length ≤ (cover.map budget).sum := by
  classical
  induction cover generalizing charges with
  | nil =>
    cases charges with
    | nil => simp
    | cons x xs => exact absurd (mem x (by simp)) (by simp)
  | cons x xs ih =>
    have sub : ∀ y ∈ charges.filter (· != x), y ∈ xs := by
      intro y hy
      simp at hy
      exact (List.mem_cons.mp (mem y hy.1)).resolve_left hy.2
    have cb : ∀ y ∈ xs, (charges.filter (· != x)).count y ≤ budget y := by
      intro y hy
      exact Nat.le_trans (List.Sublist.count_le y List.filter_sublist)
        (cap y (List.mem_cons_of_mem _ hy))
    have h := ih _ sub cb
    have e : (charges.filter (· != x)).length + charges.count x = charges.length := by
      clear h cb sub cap mem
      induction charges with
      | nil => simp
      | cons a t it =>
        by_cases ha : a = x <;> simp [ha] <;> omega
    have hx : charges.count x ≤ budget x := cap x (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Every visit but the last must witness positive slack immediately
before or after the vertex. The two slacks decay even in skipped rounds. -/
theorem visits (before after : Nat → Nat)
    (l : ∀ i, before (i+1) ≤ before i - 1)
    (r : ∀ i, after (i+1) ≤ after i - 1)
    (ts : List Nat) (inc : ts.Pairwise (· < ·))
    (live : ∀ i ∈ ts, ∀ j ∈ ts, i < j → 0 < before i ∨ 0 < after i) :
    ts.length ≤ 1 + max (before 0) (after 0) := by
  have aux (xs : List Nat) (ord : xs.Pairwise (· < ·)) (sub : ∀ i ∈ xs, i ∈ ts)
      (k : Nat) (lb : ∀ i ∈ xs, k ≤ i) :
      xs.length ≤ 1 + (max (before 0) (after 0) - k) := by
    induction xs generalizing k with
    | nil => simp
    | cons i t ih =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
      specialize ih tail (fun a ha => sub a (List.mem_cons_of_mem _ ha)) (i+1) lt
      have lo := lb i (by simp)
      cases t with
      | nil => simp
      | cons j u =>
        have pos := live i (sub i (by simp)) j (sub j (by simp)) (lt j (by simp))
        have := decay before l i
        have := decay after r i
        rw [List.length_cons]
        omega
  exact aux ts inc (fun _ h => h) 0 (fun _ _ => Nat.zero_le _)

end LinearMatroid.CoverRepair
