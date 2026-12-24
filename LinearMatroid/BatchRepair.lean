import LinearMatroid.Freeze
import LinearMatroid.SampleCut

/-! A single filter for arbitrary families and simultaneous multi-unit
progress from projections with small rank. Lists are expensive first. -/
namespace LinearMatroid.BatchRepair
open Classical SampleCut Freeze LocalOrder
noncomputable section
variable {α ι : Type}

def keep (F : ι → Rank α) (S : Mask α) (x : α) (t : List α) :=
  ∃ i, weak (F i) S x t

theorem safe (F : ι → Rank α) (S : Mask α) (x : α) (t : List α) (i : ι)
    (win : takeItem (F i) allItems x t) : keep F S x t :=
  ⟨i, (SampleCut.safe (F i) S x t).2 win⟩

theorem identity (F : ι → Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (nd : xs.Nodup) :
    mass xs (fun S => tally (keep F S) xs) =
      2 * mass xs (fun S => tally (fun x t => ∃ i, takeItem (F i) S x t) xs) := by
  have free (S : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
      keep F (SampleCut.flip x S) x t = keep F S x t := by
    have eq : seen (SampleCut.flip x S) t = seen S t := by
      funext y; by_cases h : y = x <;> simp [seen,SampleCut.flip,h,fresh]
    simp only [keep,weak,eq]
  rw [twice xs full _ free xs nd]
  simp only [takeItem,keep,weak,← exists_and_left]

private theorem grow (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A B : Mask α) (small : M.r A < M.r B) :
    ∃ b, B b ∧ M.r A < M.r (add b A) := by
  apply Classical.byContradiction
  intro h
  have z (ys : List α) : tally (pick M A B) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons y t ih =>
      have p : ¬ pick M A B y t :=
        fun u => h ⟨y,u.1,Rank.smaller (fun _ e => Or.inl e) u.2⟩
      simp [tally,p,ih]
  have a := total M A B xs
  have b := total M B A xs
  rw [show pool B A xs = pool A B xs by funext y; simp [pool,seen,full,or_comm]] at b
  have := z xs
  omega

/-- Free at most t rows while preserving at least t units of prefix
gain (or the entire gain when it is smaller). -/
theorem witness (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B X : Mask α) (t : Nat) (P : Mask α) (pb : Sub P B) :
    ∃ C, Sub P C ∧ Sub C B ∧ M.r B ≤ M.r C + t ∧
      min t (M.r (join P X) - M.r P) ≤ M.r (join C X) - M.r C := by
  by_cases stop : M.r B ≤ M.r P + t
  · exact ⟨P,fun _ h => h,pb,stop,Nat.min_le_right _ _⟩
  have next : ∃ b, B b ∧ M.r P < M.r (add b P) ∧
      min t (M.r (join P X) - M.r P) ≤ M.r (join (add b P) X) - M.r (add b P) := by
    by_cases small : M.r (join P X) < M.r B
    · obtain ⟨b,hb,inc⟩ := grow M xs full _ _ small
      have more := Rank.smaller (fun _ h => Or.inl h : Sub P (join P X)) inc
      refine ⟨b,hb,more,?_⟩
      have := M.step b P
      rw [show join (add b P) X = add b (join P X) by funext y; simp [join,add,or_assoc]]
      omega
    · obtain ⟨b,hb,inc⟩ := grow M xs full P B (by omega)
      refine ⟨b,hb,inc,?_⟩
      have := M.step b P
      have := M.step b (join P X)
      rw [show join (add b P) X = add b (join P X) by funext y; simp [join,add,or_assoc]]
      omega
  obtain ⟨b,hb,inc,gain⟩ := next
  have sub : Sub (add b P) B := fun y h => h.elim (fun e => e.symm ▸ hb) (pb y)
  obtain ⟨C,a,c,d,e⟩ := witness M xs full B X t (add b P) sub
  exact ⟨C,fun y h => a y (.inr h),c,d,by omega⟩
termination_by M.r B - M.r P
decreasing_by omega

/-- U is the part of the retained outsiders in this prefix. Each small
projection spans the original outsiders using U alone. -/
theorem progress (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B X U P : Mask α) (t : Nat) (pb : Sub P B)
    (cover : ∀ C, Sub C B → M.r B ≤ M.r C + t →
      M.r (join C U) = M.r (join C X)) :
    M.r (join P X) - M.r (join P U) ≤ (M.r (join P X) - M.r P) - t := by
  obtain ⟨C,pc,cb,rank,amount⟩ := witness M xs full B X t P pb
  have h := dr M xs full pc U
  rw [cover C cb rank] at h
  have l := total M P U xs
  rw [show pool P U xs = join P U by funext y; simp [pool,seen,full,join]] at l
  omega

def val (M : Rank α) (P X : Mask α) := M.r (join P X) - M.r P

def covers (M : Rank α) (B X U : Mask α) (t : Nat) :=
  ∀ C, Sub C B → M.r B ≤ M.r C + t → M.r (join C U) = M.r (join C X)

theorem clipped (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B X U P : Mask α) (t : Nat) (pb : Sub P B)
    (cover : covers M B X U t) :
    min t (val M P X) ≤ val M P U := by
  have := progress M xs full B X U P t pb cover
  unfold val
  omega

/-- P = cheap insiders, X = cheap outsiders, U the retained part of X.
Y = expensive insiders, V its retained part, Q = outsiders other than U.
F = insiders other than V. Only two instances of the dual rank formula
are needed. In particular the second cover is used with Q, not the set
of expensive outsiders. -/
theorem joint (M D : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B T X U Y V P Q F : Mask α) (t : Nat)
    (pb : Sub P B) (qt : Sub Q T)
    (primal : covers M B X U t) (dual : covers D T Y V t)
    (before : val M P U = val D Q Y) (after : val M F U = val D Q V) :
    val M P X - val M F U ≤ val M P X - t := by
  have := clipped M xs full B X U P t pb primal
  have := clipped D xs full T Y V Q t qt dual
  omega

/-- A retained set that contains every greedy jump preserves prefix
rank. xs is the particular prefix in decreasing order. -/
theorem spans (M : Rank α) (C X U : Mask α) (xs : List α)
    (sub : Sub U X)
    (keepAll : ∀ x t, (∃ a, xs = a ++ x::t) → pick M C X x t → U x) :
    M.r (join C (seen U xs)) = M.r (join C (seen X xs)) := by
  have h : tally (pick M C X) xs ≤ tally (pick M C U) xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      specialize ih (fun y u ⟨a,e⟩ => keepAll y u ⟨x::a,by simp [e]⟩)
      have imp (a : pick M C X x t) : pick M C U x t :=
        ⟨keepAll x t ⟨[],rfl⟩ a, Rank.smaller (fun y e =>
          e.imp_right (fun z => ⟨z.1,sub y z.2⟩)) a.2⟩
      simp only [tally]
      grind
  have a := total M C X xs
  have b := total M C U xs
  have z := total M (pool C U xs) X xs
  rw [show pool (pool C U xs) X xs = pool C X xs by
    funext x; have := sub x; simp only [pool,seen]; grind] at z
  change M.r (pool C U xs) = M.r (pool C X xs)
  omega

end
end LinearMatroid.BatchRepair
