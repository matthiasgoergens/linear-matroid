import LinearMatroid.ReleaseTail
import LinearMatroid.SquareRepair

/-! Sampling whole blocks. An inside decision persists across arbitrary
later releases containing its supporting rows. -/
namespace LinearMatroid.BlockSponsor
open Classical LocalOrder ReleaseTail
noncomputable section
variable {α : Type}

theorem persists (M : Rank α) (B U V : Mask α) (x : α) (t : List α)
    (more : ∀ y, B y → U y → V y) (present : V x)
    (win : pick M (fun y => B y ∧ ¬ U y) (fun _ => True) x t) :
    pick M (fun y => B y ∧ ¬ V y) V x t := by
  refine ⟨present,Rank.smaller ?_ win.2⟩
  intro y h
  rcases h with h|h
  · exact .inl ⟨h.1,fun u => h.2 (more y h.1 u)⟩
  · exact .inr ⟨h.1,trivial⟩

/-- A sum over the same block indices with and without their sampling bits. -/
def gated (i : α) (f : Mask α → Rat) (S : Mask α) : Rat :=
  if S i then f S else 0

theorem coin (p : Rat) (i : α) (f : Mask α → Rat)
    (same : ∀ S, f (add i S) = f S)
    (xs : List α) (nd : xs.Nodup) (mem : i ∈ xs)
    (S : Mask α) (absent : ¬ S i) :
    mean p (gated i f) xs S = p * mean p f xs S := by
  induction xs generalizing S with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases e : i = a
    · subst a
      have pair (ys : List α) (skip : i ∉ ys) (T : Mask α) (no : ¬ T i) :
          mean p (gated i f) ys T = 0 ∧
          mean p (gated i f) ys (add i T) = mean p f ys T ∧
          mean p f ys (add i T) = mean p f ys T := by
        induction ys generalizing T with
        | nil => simp [mean,gated,no,same,add]
        | cons b ys rec =>
          simp at skip
          obtain ⟨x,y,z⟩ := rec skip.2 T no
          obtain ⟨r,s,t⟩ := rec skip.2 (add b T) (by simp [add,no,skip.1])
          have sw : add b (add i T) = add i (add b T) := by
            funext u; simp [add,or_left_comm]
          simp only [mean,sw,x,y,z,r,s,t,avg]
          grind
      obtain ⟨a,b,c⟩ := pair xs nd.1 S absent
      simp only [mean,a,b,c,avg]
      grind
    · have h := (List.mem_cons.mp mem).resolve_left e
      rw [mean,mean,ih nd.2 h S absent,ih nd.2 h (add a S) (by simp [add,e,absent])]
      unfold avg
      grind

def totalPay (f : α → Mask α → Rat) (labels : List α) (S : Mask α) :=
  (labels.map fun i => f i S).sum

theorem charge (p : Rat) (f : α → Mask α → Rat)
    (same : ∀ i S, f i (add i S) = f i S)
    (xs : List α) (nd : xs.Nodup) :
    let empty : Mask α := fun _ => False
    mean p (totalPay (fun i => gated i (f i)) xs) xs empty =
      p * mean p (totalPay f xs) xs empty := by
  intro empty
  suffices ∀ ys : List α, (∀ i ∈ ys, i ∈ xs) →
      mean p (totalPay (fun i => gated i (f i)) ys) xs empty =
        p * mean p (totalPay f ys) xs empty from this xs (by simp)
  intro ys
  induction ys with
  | nil =>
    intro _
    have zero (l : List α) (S : Mask α) : mean p (fun _ => 0) l S = 0 := by
      induction l generalizing S <;> simp_all [mean,avg] <;> grind
    have e (g : α → Mask α → Rat) : totalPay g [] = fun _ => 0 := by funext T; simp [totalPay]
    rw [e,e,zero]; grind
  | cons i ys ih =>
    intro sub
    have cons (g : α → Mask α → Rat) :
        totalPay g (i::ys) = fun T => g i T + totalPay g ys T := by
      funext T; simp [totalPay]
    rw [cons,cons,ReleaseTail.linear,ReleaseTail.linear,
        coin p i (f i) (same i) xs nd (sub i (by simp)) empty (by simp [empty]),
        ih (fun j h => sub j (by simp [h]))]
    grind

end
end LinearMatroid.BlockSponsor
