import LinearMatroid.ForestCount
import LinearMatroid.MaskLength

namespace LinearMatroid.MaskSpan
open ContactForest
variable {α : Type}

def flat (P : α → Bool) (e : α × α) := P e.1 = P e.2

def spans (G F : List (α × α)) :=
  F ⊆ G ∧ ∀ P, (∀ e ∈ F, flat P e) → ∀ e ∈ G, flat P e

def gap (p : α → Int) (e : α × α) := p e.2 - p e.1

def best (G F : List (α × α)) (p : α → Int) :=
  spans G F ∧ ∀ C, spans G C → weight p F ≤ weight p C

private theorem plus (p : α → Int) (e : α × α) (F : List (α × α)) :
    weight p (e :: F) = gap p e + weight p F := by simp [weight, gap]

variable [DecidableEq α] {G F : List (α × α)} {p : α → Int}

private theorem costErase (p : α → Int) {f : α × α} (hf : f ∈ F) :
    weight p F = gap p f + weight p (F.erase f) := by
  induction F with
  | nil => simp at hf
  | cons a F ih =>
    by_cases h : a = f
    · subst a; simp [plus]
    rw [List.erase_cons_tail (by simp [h]), plus, plus, ih (by grind)]
    omega

theorem bridge (h : best G F p) (pos : ∀ e ∈ G, 0 < gap p e)
    (f : α × α) (hf : f ∈ F) :
    ∃ P, ¬flat P f ∧ ∀ a ∈ F.erase f, flat P a := by
  apply Classical.byContradiction
  intro hno
  have s : spans G (F.erase f) := by
    refine ⟨List.Subset.trans List.erase_subset h.1.1, fun P hp => h.1.2 P ?_⟩
    intro a ha
    by_cases eq : a = f
    · subst a; exact Classical.byContradiction fun hn => hno ⟨P, hn, hp⟩
    exact hp a ((List.mem_erase_of_ne eq).mpr ha)
  have := h.2 _ s
  have := pos f (h.1.1 hf)
  have := costErase p hf
  omega

omit [DecidableEq α] in
private theorem toggle {P Q : α → Bool} {e : α × α} :
    flat (fun x => P x ^^ Q x) e ↔ (flat P e ↔ flat Q e) := by
  simp only [flat]
  cases P e.1 <;> cases P e.2 <;> cases Q e.1 <;> cases Q e.2 <;> decide

private theorem swap {f e : α × α} {M : α → Bool} (s : spans G F)
    (he : e ∈ G) (mf : ¬flat M f) (me : ¬flat M e)
    (rest : ∀ a ∈ F.erase f, flat M a) : spans G (e :: F.erase f) := by
  refine ⟨List.cons_subset.mpr ⟨he, List.Subset.trans List.erase_subset s.1⟩, ?_⟩
  intro P hp
  have pe := hp e (by simp)
  have other : ∀ a ∈ F.erase f, flat P a := fun a ha => hp a (by simp [ha])
  apply s.2
  intro a ha
  by_cases eq : a = f
  · subst a
    apply Classical.byContradiction
    intro pf
    apply me
    apply (toggle.mp (s.2 (fun x => P x ^^ M x) ?_ e he)).mp pe
    intro b hb
    apply toggle.mpr
    by_cases eb : b = f
    · subst b; exact iff_of_false pf mf
    have mem := (List.mem_erase_of_ne eb).mpr hb
    exact iff_of_true (other b mem) (rest b mem)
  exact other a ((List.mem_erase_of_ne eq).mpr ha)

/-- Every gap threshold simultaneously preserves connectivity. -/
theorem threshold (h : best G F p) (pos : ∀ a ∈ G, 0 < gap p a)
    (e : α × α) (he : e ∈ G) (P : α → Bool)
    (small : ∀ a ∈ F, gap p a ≤ gap p e → flat P a) : flat P e := by
  suffices aux : ∀ L : List (α × α), L ⊆ F → ∃ Q, (flat Q e ↔ flat P e) ∧
      (∀ a ∈ F, flat P a → flat Q a) ∧ ∀ a ∈ L, flat Q a by
    obtain ⟨Q, eq, _, done⟩ := aux F (fun _ x => x)
    exact eq.mp (h.1.2 Q done e he)
  intro L
  induction L with
  | nil => exact fun _ => ⟨P, Iff.rfl, fun _ _ x => x, by simp⟩
  | cons f L ih =>
    intro sub
    obtain ⟨hf, sub'⟩ := List.cons_subset.mp sub
    obtain ⟨Q, eq, keep, done⟩ := ih sub'
    by_cases qf : flat Q f
    · exact ⟨Q, eq, keep, by simp [qf]; exact fun a b => done (a,b)⟩
    obtain ⟨M, mf, rest⟩ := bridge h pos f hf
    have me : flat M e := by
      apply Classical.byContradiction
      intro ne
      have le := h.2 _ (swap h.1 he mf ne rest)
      rw [plus] at le
      exact qf (keep f hf (small f hf (by have := costErase p hf; omega)))
    have unchanged : ∀ a ∈ F, flat Q a → flat (fun x => Q x ^^ M x) a := by
      intro a ha qa
      have ne : a ≠ f := by rintro rfl; contradiction
      exact toggle.mpr (iff_of_true qa (rest a ((List.mem_erase_of_ne ne).mpr ha)))
    refine ⟨fun x => Q x ^^ M x, by rw [toggle]; simp [me, eq],
      fun a ha pa => unchanged a ha (keep a ha pa), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact toggle.mpr (iff_of_false qf mf)
    exact unchanged a (sub' mem) (done a mem)

private theorem unique {β : Type} [DecidableEq β] (l : List β)
    (h : ∀ x ∈ l, x ∉ l.erase x) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ l := by simpa using h a (by simp)
    refine List.nodup_cons.mpr ⟨ha, ih ?_⟩
    intro x hx hmem
    have ne : a ≠ x := by rintro rfl; contradiction
    apply h x (by simp [hx])
    rw [List.erase_cons_tail (by simp [ne])]
    exact List.mem_cons_of_mem _ hmem

theorem short (h : best G F p) (pos : ∀ e ∈ G, 0 < gap p e)
    (vs : List α) (all : ∀ x, x ∈ vs) : F.length ≤ vs.length := by
  apply MaskLength.bound vs F (fun _ _ => ⟨all _, all _⟩)
  · apply unique
    intro f hf mem
    obtain ⟨_, ne, rest⟩ := bridge h pos f hf
    exact ne (rest _ mem)
  intro f hf
  obtain ⟨P, ne, rest⟩ := bridge h pos f hf
  exact ⟨P, ne, fun a ha neq => rest a ((List.mem_erase_of_ne neq).mpr ha)⟩

end LinearMatroid.MaskSpan
