import LinearMatroid.RamLists
import LinearMatroid.RamPaint

namespace LinearMatroid.Ram
open Offline Two
open PathProof (Shade)

abbrev Data := List (Nat × Shade)

/-- One colour comparison and at most one cons per input pair. -/
def bucket (a : Shade) : Data → Run IDs
  | [] => ⟨[],8⟩
  | (x,b)::ys =>
    let t := bucket a ys
    ⟨if b = a then x::t.val else t.val,t.steps+40⟩

@[simp] theorem bucket_val (a : Shade) (ys : Data) :
    (bucket a ys).val = Packing.byShade ys a := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    rcases e with ⟨x,b⟩
    by_cases h : b = a <;> simp [bucket,h,ih,Packing.byShade]

theorem bucket_steps (a : Shade) (ys : Data) :
    (bucket a ys).steps ≤ 40*(ys.length+1) := by
  induction ys with
  | nil => simp [bucket]
  | cons e ys ih => cases e; simp only [bucket,List.length_cons]; omega

theorem bucket_len (a : Shade) (ys : Data) :
    (bucket a ys).val.length ≤ ys.length := by
  simp only [bucket_val,Packing.byShade,List.length_map]
  exact List.length_filter_le ..

theorem middle_len (ys : Data) :
    (bucket .rl ys).val.length + (bucket .la ys).val.length ≤ ys.length := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons e ys ih =>
    rcases e with ⟨x,b⟩
    cases b <;> simp [bucket] at * <;> omega

def paints (v : Path) (m : Nat) (w : Weight) : Run Data :=
  let xs := flatten v
  let t := collect (colour v m w) xs.val
  ⟨t.val,xs.steps+t.steps+32⟩

@[simp] theorem paints_val (v : Path) (m : Nat) (w : Weight) :
    (paints v m w).val =
      (PathProof.labels v).map (fun x => (x,Packing.paint v m w x)) := by
  simp only [paints,collect_val,flatten_val,colour_val]

theorem paints_steps (v : Path) (m : Nat) (w : Weight)
    (h : (PathProof.labels v).length ≤ 8192) :
    (paints v m w).steps ≤ 10^15*(v.length+(PathProof.labels v).length+1) := by
  have a := collect_steps _ (flatten v).val _ (colour_steps v m w)
  rw [flatten_val] at a
  have u := Nat.mul_le_mul_right (10^10*(v.length+(PathProof.labels v).length+1)+48) h
  have := flatten_steps v
  simp only [paints,flatten_val,Nat.reducePow] at *
  omega

end LinearMatroid.Ram
