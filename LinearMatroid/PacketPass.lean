import LinearMatroid.PacketWitness
import LinearMatroid.Branch

namespace LinearMatroid.LaminarPackets
open Offline Residual
open Forest (Tree ids eval eval_extend won extend monoEval hasKey joinWin extendWin extendIds Part
  part_append part_perm)

structure PacketBatch where
  xs : IDs
  k : Nat
  p : Pack

def rounded (l : Bool) (k : Nat) := if l then k/12 else (k+11)/12

inductive PacketTree where
  | nil
  | join (a b : PacketTree)
  | step (a : PacketTree) (b : PacketBatch)

def orig : PacketTree → Tree
  | .nil => .nil
  | .join a b => .join (orig a) (orig b)
  | .step a b => extend (orig a) (batch b.xs b.k)

def samp (l : Bool) : PacketTree → Tree
  | .nil => .nil
  | .join a b => .join (samp l a) (samp l b)
  | .step a b => extend (samp l a) (batch b.p.sample (rounded l b.k))

def marks (a : Test) : PacketTree → IDs
  | .nil => []
  | .join s t => marks a s ++ marks a t
  | .step s b => marks a s ++ b.p.pick a

def valid (l : Bool) (v : Weight) : PacketTree → Prop
  | .nil => True
  | .join s t => valid l v s ∧ valid l v t
  | .step s b => valid l v s ∧ Valid l v b.xs b.p

def cost : PacketTree → Nat
  | .nil => 0
  | .join a b => cost a + cost b
  | .step s _ => cost s + 1


private theorem subperm_part {xs ys : IDs}
    (h : ∃ zs, List.Perm zs ys ∧ xs.Sublist zs) : Part xs ys := by
  obtain ⟨zs, perm, sub⟩ := h
  exact ⟨fun _ hx => perm.subset (sub.subset hx), fun nd =>
    sub.nodup (perm.nodup_iff.mpr nd)⟩

theorem parts {l : Bool} {v : Weight} {p : PacketTree}
    (g : valid l v p) (a : Test) :
    Part (ids (samp l p)) (ids (orig p)) ∧ Part (marks a p) (ids (orig p)) := by
  induction p with
  | nil => exact ⟨⟨List.Subset.refl _,id⟩,⟨List.Subset.refl _,id⟩⟩
  | join s t hs ht =>
    rw [valid] at g
    exact ⟨part_append (hs g.1).1 (ht g.2).1, part_append (hs g.1).2 (ht g.2).2⟩
  | step s b ih =>
    rw [valid] at g
    have sub := g.2.sub
    have part := g.2.part a
    obtain ⟨r,m⟩ := ih g.1
    rw [samp,orig,marks]
    exact ⟨part_perm (part_append r (subperm_part sub)) (extendIds ..) (extendIds ..),
      part_perm (part_append m (subperm_part part)) (.refl _) (extendIds ..)⟩

theorem scale {l : Bool} {v : Weight} {p : PacketTree}
    (g : valid l v p) (t : Nat) :
    if l then eval (cheap v t) (orig p) ≤ 12*eval (cheap v t) (samp l p)
    else 12*eval (cheap v t) (samp l p) ≤ eval (cheap v t) (orig p) := by
  induction p with
  | nil => simp [orig,samp,eval]
  | join a b ha hb =>
    rw [valid] at g
    specialize ha g.1
    specialize hb g.2
    simp only [orig,samp,eval]
    cases l <;> simp at ha hb ⊢ <;> omega
  | step a b ih =>
    rw [valid] at g
    specialize ih g.1
    have h := g.2.scale t
    simp only [orig,samp,eval_extend,run_batch,rounded]
    cases l <;> simp at ih h ⊢ <;> omega

private def passes (l : Bool) (v : Weight) (s r : Tree) (x y : Nat) :=
  if l then won v s x → won v r y else won v r y → won v s x

private theorem propagate {l : Bool} {v : Weight} (inj : injective v)
    {p : PacketTree} {b : PacketBatch} {x y : Nat}
    (g : valid l v (.step p b))
    (e : partner l v x y)
    (ok : (x ∈ b.xs ∧ y ∈ b.p.sample) ∨
      (x ∉ b.xs ∧ y ∉ b.p.sample ∧ passes l v (orig p) (samp l p) x y)) :
    passes l v (orig (.step p b)) (samp l (.step p b)) x y := by
  unfold passes
  rw [orig,samp,extendWin inj,extendWin inj]
  cases l
  · have a := scale g (v y+1)
    simp only [partner, Bool.false_eq_true, ite_false, orig, samp] at a e ⊢
    rintro ⟨hy,hp⟩
    have h := monoEval v (extend (orig p) (batch b.xs b.k)) (v y+1) (v x+1) (by omega)
    refine ⟨by omega, ?_⟩
    rcases ok with ⟨hx,_⟩|⟨_,hn,old⟩
    · exact .inr hx
    · exact .inl (old (hp.resolve_right hn))
  · have a := scale g (v x+1)
    simp only [partner, ite_true, orig, samp] at a e ⊢
    rintro ⟨hx,hp⟩
    have h := monoEval v (extend (samp true p) (batch b.p.sample (rounded true b.k)))
      (v x+1) (v y+1) (by omega)
    refine ⟨by omega, ?_⟩
    rcases ok with ⟨_,hy⟩|⟨hn,_,old⟩
    · exact .inr hy
    · exact .inl (old (hp.resolve_right hn))

private theorem lift {l : Bool} {v : Weight} {p : PacketTree} (a : Test)
    (g : valid l v p) (nd : (ids (orig p)).Nodup) (inj : injective v) :
    ∀ x ∈ marks a p, x ∈ ids (orig p) ∧ ∃ y ∈ ids (samp l p), a y = !l ∧
      partner l v x y ∧ passes l v (orig p) (samp l p) x y := by
  induction p with
  | nil => simp [marks]
  | join s t hs ht =>
    rw [valid] at g
    rw [orig, ids,List.nodup_append] at nd
    intro x hx
    rw [marks, List.mem_append] at hx
    simp only [orig,samp,ids,List.mem_append]
    rcases hx with h|h
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := hs g.1 nd.1 x h
      refine ⟨.inl ix,y,.inl iy,ay,e,?_⟩
      have nh : ¬ won v (orig t) x := fun h => nd.2.2 x ix x (hasKey inj _ _ h) rfl
      have ny : ¬ won v (samp l t) y := fun h =>
        nd.2.2 y ((parts g.1 a).1.1 iy) y ((parts g.2 a).1.1 (hasKey inj _ _ h)) rfl
      simpa only [passes,joinWin,nh,ny,or_false] using tr
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := ht g.2 nd.2.1 x h
      refine ⟨.inr ix,y,.inr iy,ay,e,?_⟩
      have nh : ¬ won v (orig s) x := fun h => nd.2.2 x (hasKey inj _ _ h) x ix rfl
      have ny : ¬ won v (samp l s) y := fun h =>
        nd.2.2 y ((parts g.1 a).1.1 (hasKey inj _ _ h)) y ((parts g.2 a).1.1 iy) rfl
      simpa only [passes,joinWin,nh,ny,false_or] using tr
  | step p b ih =>
    have g' := g
    rw [valid] at g'
    rw [orig,(extendIds ..).nodup_iff,List.nodup_append] at nd
    intro x hx
    rw [marks,List.mem_append] at hx
    have ho := (extendIds (orig p) b.xs b.k).mem_iff (a := x)
    rw [orig,samp,ho]
    simp only [(extendIds ..).mem_iff,List.mem_append]
    rcases hx with h|h
    · obtain ⟨ix,y,iy,ay,e,tr⟩ := ih g'.1 nd.1 x h
      refine ⟨.inl ix,y,.inl iy,ay,e,?_⟩
      apply propagate inj g e
      exact .inr ⟨fun h => nd.2.2 x ix x h rfl,
        fun h => nd.2.2 y ((parts g'.1 a).1.1 iy) y ((subperm_part g'.2.sub).1 h) rfl,tr⟩
    · obtain ⟨y,iy,ay,e⟩ := g'.2.link a x h
      have ix := (subperm_part (g'.2.part a)).1 h
      have ny : y ∈ b.p.sample := List.mem_append_left _ iy
      exact ⟨.inr ix,y,.inr ny,ay,e,propagate inj g e (.inl ⟨ix,ny⟩)⟩

/-- The final representative mask determines genuine winners (false
mode) or genuine losers (true mode), including through later melds. -/
theorem certify {l : Bool} {v : Weight} {p : PacketTree} {a : Test}
    (g : valid l v p) (nd : (ids (orig p)).Nodup) (inj : injective v)
    (ans : ∀ x ∈ ids (samp l p), a x = true ↔ won v (samp l p) x) :
    ∀ x ∈ marks a p, won v (orig p) x ↔ l = false := by
  intro x hx
  obtain ⟨_, y, hy, ay, _, ht⟩ := lift a g nd inj x hx
  specialize ans y hy
  cases l <;> simp [passes] at ht ay ans ⊢
  · exact ht (ans.mp ay)
  · intro h
    have := ans.mpr (ht h)
    simp_all

end LinearMatroid.LaminarPackets
