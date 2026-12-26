import LinearMatroid.Cover

/-! Shared winners of two greedy scans subject to a comparison transcript.
Orders are stored expensive first, so each tail is the cheaper prefix. -/
namespace LinearMatroid.JointSeeds
open Classical
noncomputable section
variable {α : Type} (M N : Rank α) (P : α → α → Prop)

def ready (D : Mask α) (x : α) := ∀ y, P y x → D y

def both (D : Mask α) (x : α) :=
  M.r D < M.r (add x D) ∧ N.r D < N.r (add x D)

/-- D is what has already been processed. Its complement is a
nonempty obstruction when every ready residual label must win twice. -/
def stuck (D : Mask α) :=
  (∃ x, ¬ D x) ∧ ∀ x, ¬ D x → ready P D x → both M N D x

def hits (S : Mask α) := ∀ D, stuck M N P D →
  ∃ x, ¬ D x ∧ ready P D x ∧ S x

def legal : List α → Prop
  | [] => True
  | x::t => legal t ∧ x ∉ t ∧ ready P (fun y => y ∈ t) x

def shared (l : List α) : Mask α := fun x =>
  ∃ a t, l = a ++ x::t ∧ both M N (fun y => y ∈ t) x

theorem necessary (l : List α) (ok : legal P l) (full : ∀ x, x ∈ l) :
    hits M N P (shared M N l) := by
  intro D h
  have first (t : List α) (valid : legal P t) (some : ∃ x ∈ t, ¬ D x) :
      ∃ x, ¬ D x ∧ ready P D x ∧ shared M N t x := by
    induction t with
    | nil => simp at some
    | cons x t ih =>
      rw [legal] at valid
      by_cases earlier : ∃ y ∈ t, ¬ D y
      · obtain ⟨y,hy,r,a,u,e,b⟩ := ih valid.1 earlier
        exact ⟨y,hy,r,x::a,u,by simp [e],b⟩
      have sub : Sub (fun y => y ∈ t) D :=
        fun y m => Classical.byContradiction (fun no => earlier ⟨y,m,no⟩)
      have no : ¬ D x := by
        obtain ⟨y,mem,ny⟩ := some
        rcases List.mem_cons.mp mem with rfl | ht
        · exact ny
        · exact (ny (sub y ht)).elim
      have r : ready P D x := fun y p => sub y (valid.2.2 y p)
      have b := h.2 x no r
      exact ⟨x,no,r,[],t,rfl,Rank.smaller sub b.1, Rank.smaller sub b.2⟩
  obtain ⟨x,nx⟩ := h.1
  exact first l ok ⟨x,full x,nx⟩

theorem distinct {l : List α} (h : legal P l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [legal] at h
    exact List.nodup_cons.mpr ⟨h.2.1,ih h.1⟩

/-- Every partial scan obeying the seed rule can be completed. -/
theorem complete (univ : List α) (all : ∀ x, x ∈ univ) (S : Mask α)
    (hit : hits M N P S) (t : List α) (ok : legal P t) (paid : Sub (shared M N t) S) :
    ∃ l : List α, legal P l ∧ (∀ x, x ∈ l) ∧ Sub (shared M N l) S := by
  suffices aux : ∀ fuel : Nat, ∀ u : List α, univ.length < u.length + fuel →
      legal P u → Sub (shared M N u) S →
      ∃ l : List α, legal P l ∧ (∀ x, x ∈ l) ∧ Sub (shared M N l) S from
    aux (univ.length+1) t (by omega) ok paid
  intro fuel
  induction fuel with
  | zero =>
    intro u large legalU _
    have := (distinct P legalU).length_le_of_subset (l₂ := univ) (fun {x} _ => all x)
    omega
  | succ fuel ih =>
    intro u large legalU sub
    by_cases full : ∀ x, x ∈ u
    · exact ⟨u,legalU,full,sub⟩
    let D : Mask α := fun y => y ∈ u
    have step : ∃ x, ¬ D x ∧ ready P D x ∧ (both M N D x → S x) := by
      apply Classical.byContradiction
      intro bad
      have stop : stuck M N P D := by
        refine ⟨Classical.not_forall.mp full, ?_⟩
        intro x no r
        exact Classical.byContradiction fun nb => bad ⟨x,no,r,fun b => (nb b).elim⟩
      obtain ⟨x,no,r,s⟩ := hit D stop
      exact bad ⟨x,no,r,fun _ => s⟩
    obtain ⟨x,no,r,pay⟩ := step
    apply ih (x::u) (by simp; omega) (by rw [legal]; exact ⟨legalU,no,r⟩)
    rintro y ⟨a,t,e,b⟩
    cases a with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact pay b
    | cons z a =>
      simp at e
      exact sub y ⟨a,t,e.2,b⟩

theorem exactTest (univ : List α) (all : ∀ x, x ∈ univ) (S : Mask α) :
    hits M N P S ↔ ∃ l : List α, legal P l ∧ (∀ x, x ∈ l) ∧ Sub (shared M N l) S := by
  constructor
  · intro h
    exact complete M N P univ all S h [] (by simp [legal]) (by simp [Sub,shared])
  · rintro ⟨l,ok,full,sub⟩ D h
    obtain ⟨x,no,r,s⟩ := necessary M N P l ok full D h
    exact ⟨x,no,r,sub x s⟩

/-- Applies to additive nonnegative costs and cardinality. -/
theorem budget (univ : List α) (all : ∀ x, x ∈ univ)
    (f : Mask α → Nat) (mono : ∀ U V, Sub U V → f U ≤ f V) (k : Nat) :
    (∃ S, hits M N P S ∧ f S ≤ k) ↔
    ∃ l : List α, legal P l ∧ (∀ x, x ∈ l) ∧ f (shared M N l) ≤ k := by
  constructor
  · rintro ⟨S,hit,c⟩
    obtain ⟨l,ok,full,sub⟩ := (exactTest M N P univ all S).mp hit
    exact ⟨l,ok,full,Nat.le_trans (mono _ _ sub) c⟩
  · rintro ⟨l,ok,full,c⟩
    exact ⟨_,necessary M N P l ok full,c⟩

def next (S D : Mask α) : Mask α := fun x =>
  D x ∨ (ready P D x ∧ (both M N D x → S x))

def rounds (S : Mask α) : Nat → Mask α
  | 0 => fun _ => False
  | n+1 => next M N P S (rounds S n)

theorem stable (S : Mask α) :
    hits M N P S ↔ ∀ D, Sub (next M N P S D) D → ∀ x, D x := by
  constructor
  · intro hit D stop x
    apply Classical.byContradiction
    intro nx
    have h : stuck M N P D := by
      refine ⟨⟨x,nx⟩,?_⟩
      intro y ny r
      exact Classical.byContradiction fun no =>
        ny (stop y (Or.inr ⟨r,fun b => (no b).elim⟩))
    obtain ⟨y,ny,r,s⟩ := hit D h
    exact ny (stop y (Or.inr ⟨r,fun _ => s⟩))
  · intro full D h
    apply Classical.byContradiction
    intro bad
    have stop : Sub (next M N P S D) D := by
      rintro x (d|⟨r,p⟩)
      · exact d
      · exact Classical.byContradiction fun no => bad ⟨x,no,r,p (h.2 x no r)⟩
    obtain ⟨x,nx⟩ := h.1
    exact nx (full D stop x)

theorem parallel (univ : List α) (all : ∀ x, x ∈ univ) (S : Mask α) :
    hits M N P S ↔ ∀ x, rounds M N P S univ.length x := by
  have mono (U V : Mask α) (sub : Sub U V) :
      Sub (next M N P S U) (next M N P S V) := by
    rintro x (d|⟨r,p⟩)
    · exact Or.inl (sub x d)
    · exact Or.inr ⟨fun y e => sub y (r y e),fun b =>
        p ⟨Rank.smaller sub b.1,Rank.smaller sub b.2⟩⟩
  constructor
  · intro h x
    obtain ⟨l,ok,full,paid⟩ := (exactTest M N P univ all S).mp h
    have step (t : List α) (legalT : legal P t) (sub : Sub (shared M N t) S) :
        Sub (fun y => y ∈ t) (rounds M N P S t.length) := by
      induction t with
      | nil => simp [Sub]
      | cons y t ih =>
        rw [legal] at legalT
        have prev := ih legalT.1 (by
          rintro z ⟨a,u,e,b⟩
          exact sub z ⟨y::a,u,by simp [e],b⟩)
        intro z mem
        rw [List.length_cons,rounds]
        apply mono _ _ prev
        rcases List.mem_cons.mp mem with rfl | m
        · exact Or.inr ⟨legalT.2.2,fun b => sub _ ⟨[],t,rfl,b⟩⟩
        · exact Or.inl m
    have up (n : Nat) (le : l.length ≤ n) : rounds M N P S n x := by
      induction le with
      | refl => exact step l ok paid x (full x)
      | step _ ih => exact Or.inl ih
    exact up _ ((distinct P ok).length_le_of_subset (fun {y} _ => all y))
  · intro h
    apply (stable M N P S).mpr
    intro D stop x
    have reach (n : Nat) : Sub (rounds M N P S n) D := by
      induction n with
      | zero => exact fun _ p => False.elim p
      | succ n ih => exact fun y p => stop y (mono _ _ ih y p)
    exact reach _ x (h x)

end
end LinearMatroid.JointSeeds
