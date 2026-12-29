import LinearMatroid.RectangleSpan
import LinearMatroid.ReserveSplit

/-! Replacing an entire outsider set while retaining its two anchor extensions. -/
namespace LinearMatroid.ProbePool
open RectangleSpan
variable {α : Type}

def plus (A : Mask α) (xs : List α) : Mask α := fun x => A x ∨ x ∈ xs

def fits (M : Rank α) (A : Mask α) (xs : List α) : Prop :=
  M.r (plus A xs) = M.r A + xs.length

theorem peel (M : Rank α) (A : Mask α) (x : α) (xs : List α)
    (h : fits M A (x::xs)) :
    fits M A xs ∧ M.r (plus A xs) < M.r (add x (plus A xs)) := by
  have ub (ys : List α) : M.r (plus A ys) ≤ M.r A + ys.length := by
    induction ys with
    | nil =>
      rw [show plus A [] = A by funext y; simp [plus]]
      simp
    | cons y ys ih =>
      rw [show plus A (y::ys) = add y (plus A ys) by
        funext z; simp [plus, add]; grind, List.length_cons]
      have := M.step y (plus A ys)
      omega
  unfold fits at *
  rw [show plus A (x::xs) = add x (plus A xs) by
    funext z; simp [plus, add]; grind, List.length_cons] at h
  have := M.step x (plus A xs)
  have := ub xs
  omega

theorem extend (M : Rank α) (A : Mask α) (x : α) (xs : List α)
    (h : fits M A xs) (gain : M.r (plus A xs) < M.r (add x (plus A xs))) :
    fits M A (x::xs) := by
  unfold fits at *
  rw [show plus A (x::xs) = add x (plus A xs) by
    funext z; simp [plus, add]; grind, List.length_cons]
  have := M.step x (plus A xs)
  omega

/-- Preserve an arbitrary fixed part, replacing all remaining outsiders.
Taking the fixed list empty gives the simultaneous extension theorem. -/
theorem replaceAll (M N : Rank α) (X P A B : Mask α)
    (cover : ∀ F G : Mask α, ∀ x, X x →
      M.r F < M.r (add x F) → N.r G < N.r (add x G) →
      ∃ y, P y ∧ M.r F < M.r (add y F) ∧ N.r G < N.r (add y G))
    (xs zs : List α) (hx : ∀ x ∈ xs, X x)
    (l : fits M A (xs ++ zs)) (r : fits N B (xs ++ zs)) :
    ∃ ys : List α, ys.length = xs.length ∧ (∀ y ∈ ys, P y) ∧
      fits M A (ys ++ zs) ∧ fits N B (ys ++ zs) := by
  induction xs generalizing zs with
  | nil => exact ⟨[], rfl, by simp, l, r⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := peel M A x (xs ++ zs) l
    obtain ⟨c,d⟩ := peel N B x (xs ++ zs) r
    obtain ⟨y,hy,u,v⟩ := cover _ _ x (hx x (by simp)) b d
    have move (K : Rank α) (D : Mask α) (h : fits K D (y :: (xs ++ zs))) :
        fits K D (xs ++ y::zs) := by
      unfold fits at *
      rw [show plus D (xs ++ y::zs) = plus D (y :: (xs ++ zs)) by
        funext z; simp [plus]; grind]
      simp only [List.length_append,List.length_cons] at *
      omega
    obtain ⟨ys,len,hp,f,g⟩ := ih (y::zs) (fun w hw => hx w (by simp [hw]))
      (move M A (extend M A y _ a u)) (move N B (extend N B y _ c v))
    exact ⟨ys ++ [y], by simp [len], by simp; grind, by simpa using f, by simpa using g⟩

/-- Build a single pool for every possible pair of starting masks. -/
theorem pool (M N : Rank α) (mm : Mono M) (mn : Mono N)
    (X : Mask α) (m : Nat) (a : M.r X ≤ m) (b : N.r X ≤ m) :
    ∃ ps : List α, ps.length ≤ cap m m ∧ (∀ x ∈ ps, X x) ∧
      ∀ A B : Mask α, ∀ xs : List α, (∀ x ∈ xs, X x) →
      fits M A xs → fits N B xs →
      ∃ ys : List α, ys.length = xs.length ∧ (∀ y ∈ ys, y ∈ ps) ∧
        fits M A ys ∧ fits N B ys := by
  classical
  let good (ps : List α) := Legal M N (ps.map (fun x => (x,x))) ∧ ∀ x ∈ ps, X x
  have bound (ps : List α) (h : good ps) : ps.length ≤ cap m m := by
    have q := height M N mm mn m m X X a b _ h.1 (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact ⟨h.2 x hx,h.2 x hx⟩)
    simpa using q
  have maximal (t : Nat) (ps : List α) (h : good ps) (room : cap m m ≤ ps.length+t) :
      ∃ qs, good qs ∧ ∀ x, ¬ good (x::qs) := by
    induction t generalizing ps with
    | zero =>
      refine ⟨ps,h,fun x hx => ?_⟩
      have := bound _ hx
      simp at this
      omega
    | succ t ih =>
      by_cases r : ∃ x, good (x::ps)
      · obtain ⟨x,hx⟩ := r
        exact ih _ hx (by simp; omega)
      · exact ⟨ps,h,fun x hx => r ⟨x,hx⟩⟩
  obtain ⟨ps,h,stop⟩ := maximal (cap m m) [] ⟨trivial,by simp⟩ (by simp)
  refine ⟨ps,bound _ h,h.2,?_⟩
  intro A B xs hx l r
  have cover : ∀ F G : Mask α, ∀ x, X x →
      M.r F < M.r (add x F) → N.r G < N.r (add x G) →
      ∃ y ∈ ps, M.r F < M.r (add y F) ∧ N.r G < N.r (add y G) := by
    intro F G x inX left right
    apply Classical.byContradiction
    intro no
    apply stop x
    let cl (K : Rank α) (U : Mask α) := fun y => U y ∨ (y ∈ ps ∧ K.r (add y U) ≤ K.r U)
    -- Use masks of blocked pool elements rather than assuming closure axioms.
    have blocked (K : Rank α) (mono : Mono K) (U : Mask α)
        (gain : K.r U < K.r (add x U)) :
        K.r (cl K U) < K.r (add x (cl K U)) := by
      let ext (ts : List α) := fun y => U y ∨ (y ∈ ts ∧ K.r (add y U) ≤ K.r U)
      have eq (ts : List α) : K.r (ext ts) = K.r U := by
        induction ts with
        | nil => rw [show ext [] = U by funext z; simp [ext]]
        | cons z ts ih =>
          by_cases e : K.r (add z U) ≤ K.r U
          · rw [show ext (z::ts) = add z (ext ts) by funext w; simp [ext,add]; grind]
            have := K.diminish z U (ext ts) (fun _ hw => .inl hw)
            have := K.step z (ext ts)
            omega
          · rw [show ext (z::ts) = ext ts by funext w; simp [ext]; grind, ih]
      change K.r (ext ps) < _
      rw [eq ps]
      exact Nat.lt_of_lt_of_le gain (mono (by
        intro w hw
        exact Or.imp_right (fun h => .inl h) hw))
    refine ⟨⟨h.1,cl M F,cl N G,blocked M mm F left,blocked N mn G right,?_⟩,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      simp only [cl]
      grind
    · simp; exact ⟨inX,h.2⟩
  simpa using replaceAll M N X (fun x => x ∈ ps) A B cover xs [] hx
    (by simpa using l) (by simpa using r)

theorem duel (m k j cheap dear : Nat) (size : 4*k < m) (half : m ≤ 2*j)
    (answers : j = cheap + dear) : k < cheap ∨ k < dear := by omega

end LinearMatroid.ProbePool
