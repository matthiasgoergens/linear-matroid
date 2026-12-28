import LinearMatroid.ConeDeletion

/-! Small cuts in the actual prefix seen by a rejected label. -/
namespace LinearMatroid.PrefixNet
open Classical ChainClaims
noncomputable section
variable {α β : Type}

def cut (M : Rank α) (x : α) (Y C : Mask α) :=
  let A := fun z => Y z ∧ ¬ C z
  M.r A < M.r (add x A)

def minimal (M : Rank α) (x : α) (Y C : Mask α) :=
  cut M x Y C ∧ ∀ D, Sub D C → cut M x Y D → Sub C D

private theorem strict (xs : List α) (A B : Mask α) (s : Sub A B)
    (i : α) (m : i ∈ xs) (b : B i) (a : ¬ A i) :
    count xs A < count xs B := by
  induction xs with
  | nil => contradiction
  | cons x t ih =>
    have := mono t (p := A) (q := B) (fun y _ => s y)
    have := s x
    rcases List.mem_cons.mp m with e|m
    · subst x
      unfold count at *
      simp [a,b]; omega
    · specialize ih m
      unfold count at *
      by_cases h : A x <;> by_cases g : B x <;> simp [h,g] at * <;> omega

theorem shrink (xs : List α) (full : ∀ y, y ∈ xs)
    {M : Rank α} {x : α} {Y C : Mask α} (ok : cut M x Y C) :
    ∃ D, Sub D C ∧ minimal M x Y D := by
  suffices ∀ n, count xs C = n → ∃ D, Sub D C ∧ minimal M x Y D from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    intro e
    by_cases h : ∃ D, Sub D C ∧ cut M x Y D ∧ ∃ i, C i ∧ ¬D i
    · obtain ⟨D,s,t,i,u,v⟩ := h
      have := strict xs D C s i (full i) u v
      obtain ⟨F,a,b⟩ := ih (count xs D) (by omega) t rfl
      exact ⟨F,fun j m => s j (a j m),b⟩
    exact ⟨C,fun _ m => m,ok,fun D s t i u => Classical.byContradiction
      (fun v => h ⟨D,s,t,i,u,v⟩)⟩

def region (cone : β → Mask α) (row : List β) : Mask α := fun y => ∃ b ∈ row, cone b y

theorem avoid (xs : List α) (cone : β → Mask α) (net : Mask α) (k : Nat)
    (hit : ∀ b, k ≤ count xs (cone b) → ∃ y, cone b y ∧ net y)
    (row : List β) (miss : ∀ y, region cone row y → ¬net y) :
    count xs (region cone row) ≤ row.length*k := by
  induction row with
  | nil => simp [count,region]
  | cons b bs ih =>
    have lt : count xs (cone b) < k := Nat.lt_of_not_ge fun e => by
      obtain ⟨y,a,t⟩ := hit b e
      exact miss y ⟨b,.head _,a⟩ t
    have r := ih fun y ⟨z,m,c⟩ => miss y ⟨z,.tail _ m,c⟩
    have j := join xs (cone b) (region cone bs)
    have u := mono xs (p := region cone (b::bs))
      (q := fun y => cone b y ∨ region cone bs y) (fun y _ h => by simpa [region] using h)
    rw [List.length_cons,Nat.succ_mul]
    omega

def apart (C D : Mask α) := ∀ y, C y → ¬ D y

/-- Disjoint surviving claims give an equally large packing of small
minimal cuts. No knowledge of the actual prefix is required to build the net. -/
theorem localise (M : Rank α) (x : α) (Y : Mask α) (xs : List α)
    (full : ∀ y, y ∈ xs) (cone : β → Mask α) (net : Mask α) (k d : Nat)
    (hit : ∀ b, k ≤ count xs (cone b) → ∃ y, cone b y ∧ net y)
    (rows : List (List β))
    (good : ∀ r ∈ rows, r.length ≤ d ∧ cut M x Y (region cone r) ∧
      Sub (region cone r) Y ∧ apart (region cone r) net)
    (pack : rows.Pairwise (fun a b => apart (region cone a) (region cone b))) :
    ∃ cuts : List (Mask α), cuts.length = rows.length ∧ cuts.Pairwise apart ∧
      (∀ C ∈ cuts, minimal M x Y C ∧ Sub C Y ∧ count xs C ≤ d*k) ∧
      ∀ C ∈ cuts, ∃ r ∈ rows, Sub C (region cone r) := by
  induction rows with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨a,p⟩ := List.pairwise_cons.mp pack
    obtain ⟨t,e,q,m,b⟩ := ih (fun s w => good s (.tail _ w)) p
    obtain ⟨l,c,s,u⟩ := good r (.head _)
    obtain ⟨D,v,f⟩ := shrink xs full c
    have bound := Nat.le_trans (mono xs (p := D) (q := region cone r) (fun i _ => v i))
      (Nat.le_trans (avoid xs cone net k hit r u) (Nat.mul_le_mul_right k l))
    refine ⟨D::t,by simp [e],List.pairwise_cons.mpr ⟨?_,q⟩,?_,?_⟩
    · intro C h
      obtain ⟨w,hw,g⟩ := b C h
      exact fun i j k => a w hw i (v i j) (g i k)
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨f,fun i j => s i (v i j),bound⟩
      exact m C h
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨r,.head _,v⟩
      obtain ⟨w,hw,g⟩ := b C h
      exact ⟨w,.tail _ hw,g⟩

/-- If a net meets the first k entries of a list, it meets every
prefix of length at least k. -/
theorem transfer (early late : List α) (k : Nat) (net : Mask α)
    (long : k ≤ early.length)
    (hit : ∃ y ∈ (early ++ late).take k, net y) : ∃ y ∈ early, net y := by
  rw [List.take_append_of_le_length long] at hit
  obtain ⟨y,h,g⟩ := hit
  exact ⟨y,List.mem_of_mem_take h,g⟩

end
end LinearMatroid.PrefixNet
