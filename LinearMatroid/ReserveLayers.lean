import LinearMatroid.MultiReserve

/-! Count two simultaneous marks per path. At each step put one into the
first layer accepting either mark and reserve the other. Newest row first. -/
namespace LinearMatroid.ReserveLayers
open Classical Freeze HiddenHierarchy
noncomputable section
variable {α : Type}

structure Row (α : Type) where
  booked : α
  other : α
  level : Nat

def pool (S : Mask α) (f : Row α → α) (P : Mask (Row α)) (l : List (Row α)) : Mask α :=
  fun a => S a ∨ ∃ x ∈ l, P x ∧ f x = a

def count (P : Mask (Row α)) (l : List (Row α)) :=
  (l.filter (fun x => decide (P x))).length

def layer (k : Nat) (x : Row α) := x.level = k
def deep (k : Nat) (x : Row α) := k ≤ x.level

variable (M : Rank α) (S : Mask α)
def grows (T : Mask α) (a : α) := M.r T < M.r (add a T)

inductive Good : List (Row α) → Prop
  | nil : Good []
  | step {x : Row α} {l} (tail : Good l)
      (book : grows M (pool S Row.booked (deep 0) l) x.booked)
      (place : grows M (pool S Row.other (layer x.level) l) x.other)
      (full : ∀ k, k < x.level → ¬ grows M (pool S Row.other (layer k) l) x.booked) :
      Good (x::l)

theorem independent (l : List (Row α)) (f : Row α → α) (P : Mask (Row α))
    (fresh : ∀ x t, (∃ u, l = u ++ x::t) → P x → grows M (pool S f P t) (f x)) :
    M.r (pool S f P l) = M.r S + count P l := by
  induction l with
  | nil =>
    rw [show pool S f P [] = S by funext a; simp [pool]]
    simp [count]
  | cons x t ih =>
    have e := ih (by
      rintro y v ⟨u,eq⟩
      exact fresh y v ⟨x::u,by simp [eq]⟩)
    by_cases h : P x
    · have up := fresh x t ⟨[],rfl⟩ h
      unfold grows at up
      have := M.step (f x) (pool S f P t)
      rw [show pool S f P (x::t) = add (f x) (pool S f P t) by
        funext a; simp only [pool,List.mem_cons,add]; grind]
      rw [show count P (x::t) = count P t + 1 by simp [count,h]]
      omega
    · rw [show pool S f P (x::t) = pool S f P t by
        funext a; simp only [pool,List.mem_cons]; grind]
      simpa [count,h] using e

theorem rows {l} (h : Good M S l) (x : Row α) (t : List (Row α))
    (mem : ∃ u, l = u ++ x::t) :
    grows M (pool S Row.booked (deep 0) t) x.booked ∧
    grows M (pool S Row.other (layer x.level) t) x.other ∧
    ∀ k, k < x.level → ¬ grows M (pool S Row.other (layer k) t) x.booked := by
  obtain ⟨u,rfl⟩ := mem
  induction u with
  | nil => cases h with | step _ a b c => exact ⟨a,b,c⟩
  | cons _ _ ih => cases h with | step g _ _ _ => exact ih g

variable (xs : List α) (all : ∀ a, a ∈ xs)
include xs all

theorem half {l} (h : Good M S l) (k : Nat) :
    2 * count (deep (k+1)) l ≤ count (deep k) l := by
  let A := pool S Row.other (layer k) l
  let B := pool S Row.booked (deep (k+1)) l
  have ra : M.r A = M.r S + count (layer k) l := by
    apply independent
    intro x t m hx
    unfold layer at hx
    rw [← hx]
    exact (rows M S h x t m).2.1
  have rb : M.r B = M.r S + count (deep (k+1)) l := by
    apply independent
    intro x t m _
    apply Rank.smaller _ (rows M S h x t m).1
    rintro a (s|⟨v,hv,_,rfl⟩)
    · exact .inl s
    exact .inr ⟨v,hv,Nat.zero_le _,rfl⟩
  have flat : M.r (join A B) = M.r A := by
    apply TwoHop.absorb M xs all
    rintro z (s|⟨x,m,d,rfl⟩)
    · have a : A z := .inl s
      exact mono M xs all (fun _ e => e.elim (fun eq => eq.symm ▸ a) id)
    obtain ⟨u,t,e⟩ := List.append_of_mem m
    have no := (rows M S h x t ⟨u,e⟩).2.2 k d
    apply Nat.le_of_not_gt
    intro up
    exact no (Rank.smaller (by
      rintro a (s|⟨v,hv,g,rfl⟩)
      · exact .inl s
      exact .inr ⟨v,by simp [e,hv],g,rfl⟩) up)
  have le := mono M xs all (show Sub B (join A B) from fun _ => Or.inr)
  have eq (u : List (Row α)) :
      count (deep k) u = count (deep (k+1)) u + count (layer k) u := by
    induction u with
    | nil => simp [count]
    | cons a u ih =>
      by_cases h1 : k ≤ a.level <;> by_cases h2 : k+1 ≤ a.level <;>
        by_cases h3 : a.level = k <;> simp [count,deep,layer,h1,h2,h3] at ih ⊢ <;> omega
  have := eq l
  omega

theorem tail {l} (h : Good M S l) (k : Nat) :
    2^k * count (deep k) l ≤ l.length := by
  induction k with
  | zero => simp only [Nat.pow_zero,Nat.one_mul,count]; exact List.length_filter_le _ _
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (half M S xs all h k)) ih

open ScanCredit TimedPaths

omit xs all in
theorem first (P : Nat → Prop) (n : Nat) (yes : P n) :
    ∃ k, P k ∧ ∀ j, j < k → ¬P j := by
  suffices ∀ m, (∃ j, j ≤ m ∧ P j) → ∃ k, P k ∧ ∀ j, j < k → ¬P j from
    this n ⟨n,Nat.le_refl _,yes⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨j,h,p⟩
    exact ⟨j,p,by intro z lt; omega⟩
  | succ m ih =>
    rintro ⟨j,h,p⟩
    by_cases a : ∃ i, i ≤ m ∧ P i
    · exact ih a
    exact ⟨j,p,fun i lt pi => a ⟨i,by omega,pi⟩⟩

inductive Assigned (D : Mask α) (L : α → Mask α) (pick : α → α → Mask α → α) :
    List (Mask α × α) → List (Row α) → Prop
  | nil : Assigned D L pick [] []
  | step {T x t l y V} {r : Row α} (rest : Assigned D L pick t l)
      (walk : Walk D L x y V)
      (free : ∀ z, V z → ¬join T (pool S Row.booked (deep 0) l) z)
      (marks : (r.booked = y ∧ r.other = pick x y V) ∨
        (r.booked = pick x y V ∧ r.other = y)) :
      Assigned D L pick ((T,x)::t) (r::l)

theorem schedule (D : Mask α) (L : α → Mask α) (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (pick : α → α → Mask α → α)
    (sel : ∀ x y V, Walk D L x y V → V (pick x y V))
    {B t} (h : Chain B t) (sub : Sub S B)
    (live : ∀ a ∈ t, M.r a.1 < M.r (add a.2 a.1)) :
    ∃ l, Assigned S D L pick t l ∧ Good M S l ∧ l.length = t.length ∧
      ∀ U, Sub S U → Sub U B →
        M.r (join U (pool S Row.booked (deep 0) l)) = M.r U + l.length := by
  induction h with
  | nil =>
    refine ⟨[],.nil,.nil,rfl,fun U su _ => ?_⟩
    rw [show join U (pool S Row.booked (deep 0) []) = U by
      funext z; simp [pool,join]; exact fun a => su z a]
    rfl
  | @cons B T t x bt _ ih =>
    have st : Sub S T := fun a h => bt a (sub a h)
    obtain ⟨l,asgn,g,len,eq⟩ := ih (fun a h => Or.inr (st a h))
      (fun a ha => live a (by simp [ha]))
    let R := pool S Row.booked (deep 0) l
    have inc : M.r (join T R) < M.r (add x (join T R)) := by
      rw [← show join (add x T) R = add x (join T R) by funext a; simp [add,join,or_assoc]]
      have h1 : M.r (join T R) = M.r T + l.length := eq T st (fun _ => Or.inr)
      have h2 : M.r (join (add x T) R) = M.r (add x T) + l.length :=
        eq _ (fun a h => Or.inr (st a h)) (fun _ a => a)
      have h3 : M.r T < M.r (add x T) := live (T,x) (by simp)
      omega
    obtain ⟨y,V,path,op⟩ := descend M D L xs all q loss early _ _ inc
    have free (z) (hz : V z) (mem : join T R z) : False := by
      have e := op z hz
      rw [show add z (join T R) = join T R by funext a; simp only [add]; grind] at e
      omega
    let v := pick x y V
    let A := fun k => pool S Row.other (layer k) l
    have vy := (ends D L path).2.1
    have vv : V v := sel x y V path
    let n := (l.map Row.level).sum + 1
    have empty : A n = S := by
      have big (a : Row α) (m : a ∈ l) : a.level < n := by
        obtain ⟨u,w,e⟩ := List.append_of_mem m
        simp [n,e]; omega
      funext a
      simp only [A,pool,layer]
      grind
    obtain ⟨k,ok,prev⟩ := first (fun i => grows M (A i) y ∨ grows M (A i) v) n
      (.inl (by rw [empty]; exact Rank.smaller (fun a h => Or.inl (st a h)) (op y vy)))
    have choice : ∃ r : Row α, r.level = k ∧ V r.booked ∧ grows M (A k) r.other ∧
        ((r.booked = y ∧ r.other = v) ∨ (r.booked = v ∧ r.other = y)) := by
      rcases ok with a|a
      · exact ⟨⟨v,y,k⟩,rfl,vv,a,.inr ⟨rfl,rfl⟩⟩
      exact ⟨⟨y,v,k⟩,rfl,vy,a,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨r,rk,vr,place,marks⟩ := choice
    have addR : pool S Row.booked (deep 0) (r::l) = add r.booked R := by
      funext z; simp only [pool,deep,R,List.mem_cons,add]; grind
    refine ⟨r::l,.step asgn path free marks,.step g ?_ ?_ ?_,by simp [len],?_⟩
    · exact Rank.smaller (fun _ => Or.inr) (op r.booked vr)
    · rw [rk]; exact place
    · intro i hi a
      apply prev i (by omega)
      change grows M (A i) r.booked at a
      rcases marks with h|h
      · exact .inl (h.1 ▸ a)
      exact .inr (h.1 ▸ a)
    · intro U su ub
      have ut : Sub U T := fun a h => bt a (ub a h)
      have h := eq U su (fun a h => Or.inr (ut a h))
      change M.r (join U R) = _ at h
      have b : M.r (join U R) < M.r (add r.booked (join U R)) :=
        Rank.smaller (fun z e => e.imp_left (ut z)) (op r.booked vr)
      have := M.step r.booked (join U R)
      rw [addR,show join U (add r.booked R) = add r.booked (join U R) by
        funext a; simp only [add,join]; grind,List.length_cons]
      omega

end
end LinearMatroid.ReserveLayers
