import LinearMatroid.Cover

/-! A bound for legal sequences of edges escaping products of flat complements.
The list is in reverse discovery order. -/
namespace LinearMatroid.RectangleSpan
open Classical
noncomputable section
variable {α β : Type} (M : Rank α) (N : Rank β)

def cap : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, s+1 => 1 + cap r (s+1) + cap (r+1) s

def Legal : List (α × β) → Prop
  | [] => True
  | e :: es => Legal es ∧ ∃ F G,
    M.r F < M.r (add e.1 F) ∧ N.r G < N.r (add e.2 G) ∧
    ∀ z ∈ es, F z.1 ∨ G z.2

theorem restrict {es : List (α × β)} (h : Legal M N es) (f : α × β → Bool) :
    Legal M N (es.filter f) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨t,F,G,a,b,c⟩ := h
    rw [List.filter_cons]
    split
    · exact ⟨ih t,F,G,a,b,fun z m => c z (List.mem_filter.mp m).1⟩
    · exact ih t

def Mono (M : Rank α) := ∀ {A B}, Sub A B → M.r A ≤ M.r B

theorem drop (mono : Mono M) {A F : Mask α} {x : α} (mem : A x)
    (outside : M.r F < M.r (add x F)) :
    M.r (fun y => A y ∧ F y) < M.r A := by
  apply Nat.lt_of_lt_of_le (Rank.smaller (fun _ h => h.2) outside)
  apply mono
  rintro y (rfl | h)
  · exact mem
  · exact h.1

theorem partition (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun x => !f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases a : f x <;> simp [a] <;> omega

theorem height (mm : Mono M) (mn : Mono N) (r s : Nat)
    (A : Mask α) (B : Mask β) (ra : M.r A ≤ r) (rb : N.r B ≤ s)
    (es : List (α × β)) (h : Legal M N es)
    (inside : ∀ z ∈ es, A z.1 ∧ B z.2) : es.length ≤ cap r s := by
  induction r generalizing s A B es with
  | zero =>
    cases es with
    | nil => exact Nat.zero_le _
    | cons e es =>
      obtain ⟨_,F,G,a,_,_⟩ := h
      have := drop M mm (inside e (by simp)).1 a
      omega
  | succ r ih =>
    induction s generalizing A B es with
    | zero =>
      cases es with
      | nil => exact Nat.zero_le _
      | cons e es =>
        obtain ⟨_,F,G,_,b,_⟩ := h
        have := drop N mn (inside e (by simp)).2 b
        omega
    | succ s jh =>
      cases es with
      | nil => exact Nat.zero_le _
      | cons e es =>
        obtain ⟨t,F,G,a,b,c⟩ := h
        obtain ⟨u,v⟩ := inside e (by simp)
        have l := drop M mm u a
        have k := drop N mn v b
        let f := fun z : α × β => decide (F z.1)
        have left := ih (s+1) (fun y => A y ∧ F y) B (by omega) rb _
          (restrict M N t f) (by
            intro z m
            obtain ⟨hz,hf⟩ := List.mem_filter.mp m
            have p := inside z (List.mem_cons_of_mem _ hz)
            exact ⟨⟨p.1,of_decide_eq_true hf⟩,p.2⟩)
        have right := jh A (fun y => B y ∧ G y) ra (by omega) _
          (restrict M N t (fun z => !f z)) (by
            intro z m
            obtain ⟨hz,hf⟩ := List.mem_filter.mp m
            have p := inside z (List.mem_cons_of_mem _ hz)
            simp [f] at hf
            exact ⟨p.1,p.2,(c z hz).resolve_left hf⟩)
        have count := partition es f
        rw [List.length_cons,cap]
        omega

end
end LinearMatroid.RectangleSpan
