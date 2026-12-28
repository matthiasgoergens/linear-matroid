import LinearMatroid.ColourCounts

/-! Overlapping row groups. A dummy common bit converts the training
miss bound to the three-intersection theorem. -/
namespace LinearMatroid.GroupColours
open Classical LocalOrder SharedSample CrossRelease
noncomputable section
variable {α β ι : Type}

def expand (G : β → Mask α) (A : Mask β) : Mask α :=
  fun i => ∃ j, A j ∧ G j i

theorem cover (M : Rank α) (B : Mask α) (x : α) (tail : List α)
    (G : β → Mask α) (colour : β → ι) (j : β) (K : List α)
    (win : wins M B x tail (fun i => G j i ∨ i ∈ K)) :
    wins M B x tail (fun i => expand G (fun k => colour k = colour j) i ∨ i ∈ K) :=
  mono M B x tail (fun _ h => h.imp_left (fun a => ⟨j,rfl,a⟩)) win

def miss (G : β → Mask α) (f : Mask α → Prop) (rows : List β) (u : Word) :=
  f (expand G (part rows u true)) ∧
    ∀ J : List β, J.length ≤ 1 →
      ¬ f (expand G (fun j => part rows u false j ∨ j ∈ J))

theorem intersect (G : β → Mask α) (f : Mask α → Prop)
    (up : ∀ A B, Sub A B → f A → f B) (rows : List β)
    (u v : Word) (hu : u.length = rows.length) (hv : v.length = rows.length)
    (a : miss G f rows u) (b : miss G f rows v) :
    2 ≤ common u v := by
  obtain ⟨e,h⟩ := shared rows u v hu hv
  apply Nat.le_of_not_gt
  intro bad
  apply b.2 (meet rows u v) (by omega)
  apply up _ _ _ a.1
  rintro i ⟨j,hj,hi⟩
  exact ⟨j,h j hj,hi⟩

def pad (f : Fn) : Fn
  | true :: u => f u
  | _ => 0

theorem scale (w c : Rat) (n : Nat) (f : Fn) :
    mass w n (fun x => c * f x) = c * mass w n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : CrossRelease.avg w (fun x => c * f x) = fun x => c * CrossRelease.avg w f x := by
      funext x
      unfold CrossRelease.avg mix headAt
      grind
    rw [mass,e,ih,mass]

theorem square (G : β → Mask α) (f : Mask α → Prop)
    (up : ∀ A B, Sub A B → f A → f B) (rows : List β)
    (w : Rat) (lo : 0 < w) (hi : 3*w ≤ 1) :
    (1+w)^2 * mass w rows.length (fun u => if miss G f rows u then 1 else 0)
      ≤ w^2 * (1+w)^rows.length := by
  let a : Fn := fun u => if miss G f rows u then 1 else 0
  have nw : 0 ≤ w := by grind
  obtain ⟨l,first,b,r⟩ := eigen w nw hi
  have bound : (1+w)^3 * mass w (rows.length+1) (pad a) ≤
      w^3 * (1+w)^(rows.length+1) := by
    apply biased w _ l _ nw b first r
    · rintro (_|⟨_|_,u⟩) _ <;> simp [pad,a] <;> grind
    · rintro (_|⟨_|_,u⟩) (_|⟨_|_,v⟩) hu hv ha hb <;>
        simp [pad,a] at hu hv ha hb
      have := intersect G f up rows u v hu hv ha hb
      simp [common]; omega
  have e : CrossRelease.avg w (pad a) = fun u => w * a u := by
    funext u
    simp [CrossRelease.avg,mix,headAt,pad,Rat.zero_add]
  rw [mass,e,scale,Rat.pow_succ (n:=rows.length)] at bound
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos lo (show 0 < 1+w by grind))
  change (1+w)^2 * mass w rows.length a * _ ≤ _
  grind

end
end LinearMatroid.GroupColours
