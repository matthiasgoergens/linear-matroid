import LinearMatroid.LinearBuffer
import LinearMatroid.LinearIndex

namespace LinearMatroid.Ram.Fast
open Offline Comparison Two Two.Direct Two.Direct.WalkMeter

/-- The shape pass has already cached counts. Each visit reads a fixed
number of fields and calls at most one buffer operation. -/
def visit (le : Oracle) : Tree → Ann → Run Saved
  | .nil, _ => ⟨⟨⟨.nil,.nil,0⟩,0,0⟩,48⟩
  | .batch s _ k j, i =>
    let a := visit le s i.left
    let p := push le a.val .nil k j 0 i.live
    ⟨p.val,a.steps+p.steps+128⟩
  | .join s t, i =>
    if i.num ≤ 2*block then
      let p := beginRun le (.join s t)
      ⟨⟨p.val,i.live,0⟩,p.steps+128⟩
    else if block < i.left.num then
      let a := visit le s i.left
      if block < i.right.num then
        let b := visit le t i.right
        let p := combine le a.val b.val i.live
        ⟨p.val,a.steps+b.steps+p.steps+128⟩
      else
        let p := push le a.val t 0 0 i.right.num i.live
        ⟨p.val,a.steps+p.steps+128⟩
    else
      let b := visit le t i.right
      let p := push le b.val s 0 0 i.left.num i.live
      ⟨p.val,b.steps+p.steps+128⟩

variable {s : Tree} {le : Oracle} {w : Weight}

theorem visit_spec (bin : Binary s) (nd : (ids s).Nodup)
    (r : Represents (ids s) le w) (inj : injective w) (big : block < n s) :
    (visit le s (note s)).val = save (walk le s) ∧
    (visit le s (note s)).steps + potential (walk le s) ≤ 10^34*mass s := by
  have live := walk_live bin nd r inj big
  induction bin with
  | nil => simp [n,ids] at big
  | leaf => simp [n,ids,block] at big
  | @pop s k j bin ih =>
    simp only [n,ids,List.append_nil] at nd r big
    obtain ⟨a,b⟩ := ih nd r big (walk_live bin nd r inj big)
    have l := (walk_limits bin nd r inj big).2
    rw [walk] at live ⊢
    obtain ⟨e,u⟩ := push_spec le (walk le s) .nil k j _ (by simp [n,ids]; unfold block at l; omega) live
    simp only [visit,note_batch_left,note_live,a]
    exact ⟨e,by simp only [mass,show n .nil = 0 from rfl,List.length_nil,Nat.reducePow] at *; omega⟩
  | @join s t ba bb ia ib =>
    simp only [walk] at live ⊢
    simp only [visit,note_join_left,note_join_right,note_num,note_live]
    by_cases sm : n (.join s t) ≤ 2*block
    · simp only [sm,ite_true,begin_val] at live ⊢
      have z := begin_steps le sm
      constructor
      · specialize live rfl
        rw [←live]; rfl
      · have pos := mass_pos (.join s t)
        simp only [potential,start,span,Nat.reducePow] at *
        omega
    simp only [sm,ite_false] at live ⊢
    obtain ⟨ds,dt,_⟩ := List.nodup_append.mp nd
    have rs : Represents (ids s) le w := fun x hx y hy =>
      r x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
    have rt : Represents (ids t) le w := fun x hx y hy =>
      r x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)
    have len := join_len s t
    by_cases a : block < n s
    · obtain ⟨ea,ca⟩ := ia ds rs a (walk_live ba ds rs inj a)
      have la := (walk_limits ba ds rs inj a).2
      simp only [a,ite_true,ea] at live ⊢
      by_cases b : block < n t
      · obtain ⟨eb,cb⟩ := ib dt rt b (walk_live bb dt rt inj b)
        have lb := (walk_limits bb dt rt inj b).2
        simp only [b,ite_true,eb] at live ⊢
        obtain ⟨e,u⟩ := combine_spec le _ _ _ la lb live
        exact ⟨e,by simp only [mass,Nat.reducePow] at *; omega⟩
      · simp only [b,ite_false] at live ⊢
        obtain ⟨e,u⟩ := push_spec le (walk le s) t 0 0 _ (by unfold block at *; omega) live
        exact ⟨e,by simp only [mass,Nat.reducePow] at *; omega⟩
    · have b : block < n t := by omega
      obtain ⟨eb,cb⟩ := ib dt rt b (walk_live bb dt rt inj b)
      have lb := (walk_limits bb dt rt inj b).2
      simp only [a,ite_false,eb] at live ⊢
      obtain ⟨e,u⟩ := push_spec le (walk le t) s 0 0 _ (by unfold block at *; omega) live
      exact ⟨e,by simp only [mass,Nat.reducePow] at *; omega⟩

def build (le : Oracle) (s : Tree) : Run (Work Tree) :=
  let t := binary s
  let i := annotate t.val
  let b := visit le t.val i.val
  let p := flush le b.val.buf b.val.live
  ⟨p.val,t.steps+i.steps+b.steps+p.steps+128⟩

theorem build_spec (nd : (ids s).Nodup) (r : Represents (ids s) le w)
    (inj : injective w) (big : block < n s) :
    (build le s).val = Direct.batch le s ∧ (build le s).steps ≤ 10^36*mass s := by
  obtain ⟨bin,e,_⟩ := binarize_spec s
  have d : (ids (binarize s)).Nodup := by rwa [e]
  have rep : Represents (ids (binarize s)) le w := by rwa [e]
  have b : block < n (binarize s) := by simpa [n,e] using big
  obtain ⟨eq,h⟩ := visit_spec bin d rep inj b
  have l := (walk_limits bin d rep inj b).2
  have a := flush_steps le (walk le (binarize s)) (Two.size (walk le (binarize s)).base)
    (by unfold block at l; omega)
  have := binary_linear s
  have := annotate_steps (binarize s)
  have := binarize_mass s
  have := mass_pos s
  simp only [build,binary_val,annotate_val,eq,save,flush_val,Direct.batch,true_and]
  simp only [potential,Nat.reducePow] at *
  omega

end LinearMatroid.Ram.Fast
