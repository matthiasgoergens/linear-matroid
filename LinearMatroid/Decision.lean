import LinearMatroid.Meld
import LinearMatroid.Quota

/-! Explicit bounded comparison trees. Every query is between two
occurrences of the instance. Labels are the secondary tie breaker.
The numerical encoding below is only used in the specification. -/
namespace LinearMatroid.Decision
open Offline Residual

inductive Code where
  | answer (mask : Test)
  | ask (x y : Nat) (yes no : Code)

def execute (w : Weight) : Code → Test
  | .answer a => a
  | .ask x y yes no => if w x ≤ w y then execute w yes else execute w no

def depth : Code → Nat
  | .answer _ => 0
  | .ask _ _ a b => 1 + max (depth a) (depth b)

def localTo (xs : IDs) : Code → Prop
  | .answer _ => True
  | .ask x y a b => x ∈ xs ∧ y ∈ xs ∧ localTo xs a ∧ localTo xs b

def factor (xs : IDs) := xs.sum+1
def label (xs : IDs) (w : Weight) (x : Nat) := w x * factor xs + x
def encode (xs : IDs) (w : Weight) (x : Nat) :=
  if x ∈ xs then label xs w x else (xs.map (label xs w)).sum + 1 + x

private theorem bounded {x : Nat} {xs : IDs} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem before {x : Nat} {xs : IDs} (w : Weight) (hx : x ∈ xs) (t : Nat) :
    encode xs w x < t * factor xs ↔ w x < t := by
  simp only [encode,hx,ite_true,label]
  have h : x < factor xs := Nat.lt_succ_of_le (bounded hx)
  constructor
  · intro he
    apply Nat.lt_of_not_ge; intro hn
    have := Nat.mul_le_mul_right (factor xs) hn
    omega
  · intro ht
    have := Nat.mul_le_mul_right (factor xs) (show w x + 1 ≤ t by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega

theorem ordered {xs : IDs} (w : Weight) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) :
    encode xs w x ≤ encode xs w y ↔ w x < w y ∨ (w x = w y ∧ x ≤ y) := by
  rcases Nat.lt_trichotomy (w x) (w y) with a|a|a
  · have e := (before w hx (w y)).mpr a
    simp [encode,hx,hy,label] at *; omega
  · simp [encode,hx,hy,label,a]
  · have e := (before w hy (w x)).mpr a
    simp [encode,hx,hy,label] at *; omega

private theorem outside {xs : IDs} (w : Weight) {x y : Nat} (hx : x ∈ xs) (hy : y ∉ xs) :
    encode xs w x < encode xs w y := by
  have h := bounded (List.mem_map_of_mem (f:=label xs w) hx)
  simp only [encode,hx,hy,ite_true,ite_false]; omega

theorem strict (xs : IDs) (w : Weight) : injective (encode xs w) := by
  intro x y e
  by_cases hx : x ∈ xs <;> by_cases hy : y ∈ xs
  · have := (ordered w hx hy).mp (Nat.le_of_eq e)
    have := (ordered w hy hx).mp (Nat.le_of_eq e.symm)
    omega
  · have := outside w hx hy; omega
  · have := outside w hy hx; omega
  · simpa [encode,hx,hy] using e

theorem realize {P : Worlds} {xs : IDs} {R : Weight → Test → Prop} {n : Nat}
    (h : Can P (fun K => ∃ a, ∀ v, K v → R v a) n) :
    ∃ c, localTo xs c ∧ depth c ≤ n ∧
      ∀ w, P (encode xs w) → R (encode xs w) (execute w c) := by
  generalize eq : (fun K : Worlds => ∃ a, ∀ v, K v → R v a) = goal at h
  induction h with
  | leaf e =>
    rw [←eq] at e
    obtain ⟨a,ha⟩ := e
    exact ⟨.answer a,trivial,Nat.zero_le _,fun w hw => ha _ hw⟩
  | @ask P goal n x y _ _ ih it =>
    obtain ⟨a,va,da,ha⟩ := ih eq
    obtain ⟨b,vb,db,hb⟩ := it eq
    by_cases hx : x ∈ xs <;> by_cases hy : y ∈ xs
    · by_cases xy : x ≤ y
      · refine ⟨.ask x y a b,⟨hx,hy,va,vb⟩,by simp [depth]; omega,?_⟩
        intro w hw
        rw [execute]
        split
        · exact ha w ⟨hw,(ordered w hx hy).mpr (by omega)⟩
        · exact hb w ⟨hw,by rw [ordered w hx hy]; omega⟩
      · refine ⟨.ask y x b a,⟨hy,hx,vb,va⟩,by simp [depth]; omega,?_⟩
        intro w hw
        rw [execute]
        split
        · exact hb w ⟨hw,by rw [ordered w hx hy]; omega⟩
        · exact ha w ⟨hw,(ordered w hx hy).mpr (by omega)⟩
    · exact ⟨a,va,by omega,fun w hw => ha w ⟨hw,Nat.le_of_lt (outside w hx hy)⟩⟩
    · exact ⟨b,vb,by omega,fun w hw => hb w ⟨hw,Nat.not_le.mpr (outside w hy hx)⟩⟩
    · by_cases xy : x ≤ y
      · exact ⟨a,va,by omega,fun w hw => ha w ⟨hw,by simp [encode,hx,hy,xy]⟩⟩
      · exact ⟨b,vb,by omega,fun w hw => hb w ⟨hw,by simp [encode,hx,hy,xy]⟩⟩

theorem offline (s : Word) (nd : (keys s).Nodup) :
    ∃ c, localTo (keys s) c ∧ depth c ≤ 4096*(keys s).length ∧ ∀ w,
      let v := encode (keys s) w
      Sync.Same (masked v s (execute w c)) (Sync.run [] (Sync.asOps v s)) := by
  obtain ⟨c,h,d,r⟩ := realize (xs:=keys s) (R:=fun v a =>
    Sync.Same (masked v s a) (Sync.run [] (Sync.asOps v s))) (heap_evaluation s nd)
  exact ⟨c,h,d,fun w => r w (strict _ _)⟩

theorem meld (s : Forest.Tree) (nd : (Forest.ids s).Nodup) :
    ∃ c, localTo (Forest.ids s) c ∧ depth c ≤ 65536*(Forest.ids s).length ∧ ∀ w,
      let v := encode (Forest.ids s) w
      Sync.Same (Forest.result v s (execute w c)) (Forest.reference v s) := by
  obtain ⟨c,h,d,r⟩ := realize (xs:=Forest.ids s) (R:=fun v a =>
    Sync.Same (Forest.result v s a) (Forest.reference v s)) (Forest.meld_evaluation s nd)
  exact ⟨c,h,d,fun w => r w (strict _ _)⟩

open Quota

private theorem fits_subset (s : Hierarchy) (xs : IDs) (h : Feasible s xs) :
    xs ⊆ labels s := by
  induction s generalizing xs with
  | leaf a =>
    rcases h with rfl|rfl <;> simp [labels]
  | join a b ia ib =>
    obtain ⟨u,v,hu,hv,p⟩ := h
    intro x hx
    rcases List.mem_append.mp (p.subset hx) with h|h
    · exact List.mem_append_left _ (ia u hu h)
    · exact List.mem_append_right _ (ib v hv h)
  | cap k s ih => exact ih _ h.1

private theorem decode {xs ys : IDs} (h : ys ⊆ xs) (w : Weight) (t : Nat) :
    above (t * factor xs) (ys.map (encode xs w)) = above t (ys.map w) := by
  unfold above
  simp only [List.length_map]
  have le : Sync.low (t * factor xs) (ys.map (encode xs w)) = Sync.low t (ys.map w) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons,List.map_cons,Sync.low_cons,Sync.low_cons,
        before w (h (by simp : x ∈ x :: ys)),ih (fun y hy => h (by simp [hy]))]
  rw [le]

theorem quota_of_solver (s : Hierarchy) (nd : (labels s).Nodup) (k : Nat)
    (solver : Can injective (Forest.Exact (compile s)) (k * Forest.nkeys (compile s))) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ k*(labels s).length ∧
      ∀ w, Optimal s w ((labels s).filter (execute w c)) := by
  unfold Forest.Exact Forest.nkeys at solver
  rw [ids_compile] at solver
  obtain ⟨c,h,d,r⟩ := realize (xs:=labels s)
    (R:=fun v a => ∀ x ∈ labels s, a x = true ↔ Forest.won v (compile s) x) solver
  refine ⟨c,h,d,fun w => ?_⟩
  have opt := optimal nd (strict (labels s) w) (r w (strict _ _))
  refine ⟨opt.1,fun ys hy => ?_⟩
  obtain ⟨card,_,dom⟩ := opt.2 ys hy
  have all (t : Nat) : above t (ys.map w) ≤ above t (((labels s).filter (execute w c)).map w) := by
    have a := dom (t * factor (labels s))
    rwa [decode (fits_subset s _ hy),decode (fits_subset s _ opt.1)] at a
  exact ⟨card,score_le all,all⟩

/-- One fixed tree handles every assignment of priorities, including ties.
The objective uses the unmodified priorities and the output is a list
of original occurrence labels. -/
theorem laminar (s : Hierarchy) (nd : (labels s).Nodup) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ 65536*(labels s).length ∧
      ∀ w, Optimal s w ((labels s).filter (execute w c)) := by
  exact quota_of_solver s nd _ (Forest.solveTree (compile s) injective (by simpa) (fun _ h => h))

end LinearMatroid.Decision
