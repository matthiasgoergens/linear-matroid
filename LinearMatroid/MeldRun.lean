import LinearMatroid.MeldWork

/-! Realise the entire destructive history with forests. We count oracle
depths, classifier calls, links and rank-slot scans. Lists and layout
witnesses here describe the machine, not RAM implementations of arrays. -/
namespace LinearMatroid.MeldTrace
open Sync MeldSync MeldForest
noncomputable section

def shorter (g f : Forest) : Forest × Nat :=
  let x := (contents g).length
  let y := (contents f).length
  let a := if x ≤ y then meld g f else meld f g
  (a.1,a.2 + slots (min x y))

theorem shorter_spec {g f : Forest} {u v : Bag}
    (a : Represents g u) (b : Represents f v) :
    Represents (shorter g f).1 (u ++ v) ∧
    (shorter g f).2 + potential (shorter g f).1 ≤ potential g + potential f + 2 := by
  unfold shorter
  dsimp only
  split
  · obtain ⟨h,p,_⟩ := meld_spec a.1.1 b.1
    exact ⟨⟨h,p.trans (a.2.append b.2)⟩,meld_price a.1.1 b.1⟩
  · obtain ⟨h,p,_⟩ := meld_spec b.1.1 a.1
    refine ⟨⟨h,p.trans ((b.2.append a.2).trans List.perm_append_comm)⟩,?_⟩
    rw [Nat.min_comm,Nat.add_comm (potential g)]
    exact meld_price b.1.1 a.1

inductive Merge : Buffer → Buffer → Forest → Forest → Forest → Nat → Prop
  | fresh (t u) : Merge (.newTree t) (.newTree u) [] [] [] 0
  | left (t s ops f) : Merge (.newTree t) (.path s ops) [] f f (freshCalls t)
  | right (t s ops f) : Merge (.path s ops) (.newTree t) f [] f (freshCalls t)
  | both {s t a b f g l r x y}
      (first : Materialise (.path s a) f l x)
      (second : Materialise (.path t b) g r y) :
      Merge (.path s a) (.path t b) f g (shorter l r).1 (x + y + (shorter l r).2)

private theorem cheap (t : Two.Tree) (nd : Distinct (.newTree t)) (n : Nat) :
    freshCalls t ≤ cost n [.newTree t] := by
  have h := (fast_fresh t nd).2.1
  have := Two.n_le_mass t
  simp [freshCalls,cost,price,localSize,batch]
  omega

theorem merge_ok (a b : Buffer) (f g : Forest) (u : ready a f) (v : ready b g)
    (x : Distinct a) (y : Distinct b) (n : Nat) (i : width a ≤ n) (j : width b ≤ n) :
    ∃ h c, Merge a b f g h c ∧ ready (combine a b) h ∧
      c + potential h ≤ potential f + potential g + cost n (atJoin a b) + 2 := by
  cases a with
  | newTree t =>
    change f = [] at u
    subst f
    cases b with
    | newTree r =>
      change g = [] at v
      subst g
      exact ⟨_,_,.fresh t r,rfl,by omega⟩
    | path s ops =>
      refine ⟨_,_,.left t s ops g,v,?_⟩
      have := cheap t x n
      rw [atJoin]; omega
  | path s ops =>
    cases b with
    | newTree t =>
      change g = [] at v
      subst g
      refine ⟨_,_,.right t s ops f,u,?_⟩
      have := cheap t y n
      rw [atJoin]; omega
    | path t more =>
      obtain ⟨l,lc,ml,pl,cl⟩ := store _ _ u x n i
      obtain ⟨r,rc,mr,pr,cr⟩ := store _ _ v y n j
      obtain ⟨h,z⟩ := shorter_spec pl pr
      refine ⟨_,_,.both ml mr,h,?_⟩
      simp [cost,atJoin]; omega

/-- Only the last version of a queue may be consumed. Final forests
represent the old live portion of the buffer, before its pending edits. -/
inductive Run : Program → Forest → Nat → Prop
  | empty : Run .empty [] 0
  | edit {p f c} (prev : Run p f c) (op) : Run (.edit p op) f c
  | meld {p q f g h x y z} (a : Run p f x) (b : Run q g y)
      (m : Merge (build p) (build q) f g h z) : Run (.meld p q) h (x+y+z)
  | ask {p f g x y} (a : Run p f x) (q) (m : Materialise (build p) f g y) :
      Run (.ask p q) g (x+y)

theorem execute (p : Program) (nd : p.labels.Nodup) (n : Nat) (cap : length p ≤ n) :
    ∃ f c, Run p f c ∧ ready (build p) f ∧
      c + potential f ≤ cost n (tasks p) + 2*length p := by
  induction p with
  | empty => exact ⟨_,_,.empty,rfl,by simp [cost,tasks,length]; decide⟩
  | edit p op ih =>
    rw [length] at cap
    obtain ⟨f,c,r,h,u⟩ := ih (List.nodup_append.mp nd).1 (by omega)
    refine ⟨_,_,.edit r op,?_,?_⟩
    · rw [build]
      cases e : build p <;> rw [e] at h <;> exact h
    · rw [tasks,length]; omega
  | meld p q ih jh =>
    rw [length] at cap
    obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
    obtain ⟨f,x,rx,fx,cx⟩ := ih a (by omega)
    obtain ⟨g,y,ry,gy,cy⟩ := jh b (by omega)
    obtain ⟨h,z,m,w,l⟩ := merge_ok _ _ f g fx gy (unique_build p a) (unique_build q b)
      n (Nat.le_trans (width_bound p) (by omega)) (Nat.le_trans (width_bound q) (by omega))
    refine ⟨_,_,.meld rx ry m,w,?_⟩
    simp only [tasks,cost,List.map_append,List.sum_append,length] at *
    omega
  | ask p q ih =>
    rw [length] at cap
    change p.labels.Nodup at nd
    obtain ⟨f,x,r,fok,cx⟩ := ih nd (by omega)
    obtain ⟨g,y,m,gok,cy⟩ := store _ _ fok (unique_build p nd) n
      (Nat.le_trans (width_bound _) (by omega))
    refine ⟨_,_,.ask r q m,?_,?_⟩
    · cases q <;> exact gok
    · simp only [tasks,cost,List.map_append,List.sum_append,length,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
      omega

/-- The costed trace counts classifier calls, decision depths, link
comparisons, shorter-array scans and the root scan, sweep volume and boundary visits after a positive batch.
One extra unit per operation suffices for comparing cached minima on meld.
Each inserted occurrence enters a forest at most once, bounded separately
by the total local input size. -/
theorem online (p : Program) (nd : p.labels.Nodup) :
    SameReports (emitted p) (reports p) ∧ Same (meaning (build p)) (exactState p) ∧
    ∃ f c, Run p f c ∧ ready (build p) f ∧
      c + length p + ((tasks p).map localSize).sum ≤
        50000 * length p + 8200 +
          16400 * (requests p * (2 + (reports p).length.log2)) := by
  obtain ⟨f,c,r,h,u⟩ := execute p nd (length p) (.refl)
  have := total_cost p
  have := linear_inputs p
  exact ⟨(correct p).2,(correct p).1,f,c,r,h,by omega⟩

end
end LinearMatroid.MeldTrace
