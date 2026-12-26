import LinearMatroid.HalfGroups
import LinearMatroid.RecordCaps

/-! Recovering the last few strict decreases of a running minimum
by their histograms. All times are public indices. -/
namespace LinearMatroid.CapWindows

variable (edge : Nat → Prop) (u : Nat → Nat) (z : Nat)

def Drop (i : Nat) :=
  edge i ∧ u i < z ∧ ∀ j < i, edge j → u i < u j

/-- Last drop in a strict prefix. This definition does not use comparisons
of upper bounds across different sources. -/
def Last (b i : Nat) :=
  i < b ∧ Drop edge u z i ∧ ∀ j < b, Drop edge u z j → j ≤ i

def FirstMin (b i : Nat) :=
  i < b ∧ edge i ∧ u i < z ∧ ∀ j < b, edge j →
    u i < u j ∨ (u i = u j ∧ i ≤ j)

theorem last_iff (b i : Nat) :
    Last edge u z b i ↔ FirstMin edge u z b i := by
  constructor
  · rintro ⟨ib,⟨ei,iz,lt⟩,endp⟩
    refine ⟨ib,ei,iz,?_⟩
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro jb ej
      by_cases ji : j < i
      · exact .inl (lt j ji ej)
      by_cases h : u j < u i
      · have dj : Drop edge u z j := by
          refine ⟨ej,by omega,?_⟩
          intro k kj ek
          have := ih k kj (by omega) ek
          omega
        have := endp j jb dj
        have : j = i := by omega
        subst j
        omega
      omega
  · rintro ⟨ib,ei,iz,early⟩
    refine ⟨ib,⟨ei,iz,?_⟩,?_⟩
    · intro j ji ej
      have := early j (by omega) ej
      omega
    · rintro j jb ⟨ej,_,sm⟩
      have := early j jb ej
      by_cases h : i < j
      · have := sm i h ei; omega
      · omega

theorem existsLast {b : Nat} (any : ∃ i < b, Drop edge u z i) :
    ∃ i, Last edge u z b i := by
  induction b with
  | zero => simp at any
  | succ b ih =>
    by_cases h : Drop edge u z b
    · exact ⟨b,Nat.lt_succ_self _,h,fun j jb _ => by omega⟩
    obtain ⟨i,ib,di⟩ := any
    have ne : i ≠ b := by intro eq; subst i; contradiction
    obtain ⟨j,jb,dj,last⟩ := ih ⟨i,by omega,di⟩
    refine ⟨j,by omega,dj,?_⟩
    intro k kb dk
    have ne : k ≠ b := by intro eq; subst k; contradiction
    exact last k (by omega) dk

/-- A round of the reverse code. Only the cutoff and graph are public.
Rows are those marked as still having a drop before the cutoff. -/
theorem histogram (E : Nat → Nat → Prop) (Z bound a guess : Nat → Nat)
    (n : Nat) (rows : List Nat)
    (lim : ∀ s ∈ rows, bound s ≤ n)
    (trueLast : ∀ s ∈ rows, Last (E s) u (Z s) (bound s) (a s))
    (legal : ∀ s ∈ rows, guess s < bound s ∧ E s (guess s))
    (counts : (rows.map a).Perm (rows.map guess)) :
    rows.map a = rows.map guess := by
  refine HalfGroups.extrema rows (fun s j => j < bound s ∧ E s j) a guess
    (fun i => u i * n + i) ?_ legal counts
  intro s m j h ne
  obtain ⟨ab,_,_,best⟩ := (last_iff _ _ _ _ _).mp (trueLast s m)
  have := lim s m
  rcases best j h.1 h.2 with lt|⟨eq,le⟩
  · have mul := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at mul
    omega
  · simp only [eq]
    omega

/-- Peeling k times either reaches the beginning or produces a cutoff.
The active times are strictly after the cutoff (all times if none). -/
inductive Peel : Nat → Nat → Option Nat → Prop where
  | stop {b k} : (∀ i < b, ¬ Drop edge u z i) → Peel (k+1) b none
  | one {b i} : Last edge u z b i → Peel 1 b (some i)
  | more {b k i c} : Last edge u z b i → Peel (k+1) i c → Peel (k+2) b c

def Active (c : Option Nat) (t : Nat) := ∀ i, c = some i → i < t

open Classical in
noncomputable def count (t : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => count t b + if t ≤ b ∧ Drop edge u z b then 1 else 0

theorem empty (b t : Nat) (h : ∀ i < b, t ≤ i → ¬ Drop edge u z i) :
    count edge u z t b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have no : ¬ (t ≤ b ∧ Drop edge u z b) := fun g => h _ (by omega) g.1 g.2
    rw [count,ih (fun i l => h i (by omega))]
    simp [no]

theorem last_count {b i : Nat} (h : Last edge u z b i) (t : Nat) :
    count edge u z t b = count edge u z t i + if t ≤ i then 1 else 0 := by
  induction b with
  | zero => have := h.1; omega
  | succ b ih =>
    have := h.1
    rw [count]
    by_cases e : i = b
    · subst b; simp [h.2.1]
    have no : ¬ Drop edge u z b := by
      intro d
      have := h.2.2 b (by omega) d
      omega
    have h' : Last edge u z b i :=
      ⟨by omega,h.2.1,fun j lt => h.2.2 j (by omega)⟩
    simp [no,ih h']

theorem make (k b : Nat) : ∃ c, Peel edge u z (k+1) b c := by
  induction k generalizing b with
  | zero =>
    by_cases h : ∃ i < b, Drop edge u z i
    · obtain ⟨i,l⟩ := existsLast edge u z h
      exact ⟨_,.one l⟩
    · exact ⟨_,.stop (fun i le d => h ⟨i,le,d⟩)⟩
  | succ k ih =>
    by_cases h : ∃ i < b, Drop edge u z i
    · obtain ⟨i,l⟩ := existsLast edge u z h
      obtain ⟨c,r⟩ := ih i
      exact ⟨c,.more l r⟩
    · exact ⟨_,.stop (fun i le d => h ⟨i,le,d⟩)⟩

theorem window {k b c} (p : Peel edge u z k b c) (t : Nat) :
    Active c t ↔ count edge u z t b < k := by
  induction p with
  | @stop b k h =>
    rw [empty edge u z b t (fun i ib _ => h i ib)]
    simp [Active]
  | @one b i h =>
    rw [last_count edge u z h t]
    simp only [Active,Option.some.injEq,forall_eq']
    by_cases lt : t ≤ i
    · simp [lt]
    · rw [empty edge u z i t (by intros; omega)]
      simp [lt]; omega
  | @more b k i c h _ ih =>
    rw [last_count edge u z h t,ih]
    by_cases lt : t ≤ i
    · simp [lt]
    · rw [empty edge u z i t (by intros; omega)]
      simp [lt]

theorem charged {k b c} (p : Peel edge u z k b c) :
    ∃ t, (∀ i, Active c i ↔ t ≤ i) ∧ count edge u z t b < k := by
  cases c with
  | none => exact ⟨0,by simp [Active],(window _ _ _ p _).mp (by simp [Active])⟩
  | some i => exact ⟨i+1,by simp [Active,Nat.succ_le_iff],(window _ _ _ p _).mp (by simp [Active])⟩

/-- Rejection is exactly a strict decrease, even if the original offer
is still hidden from the decoder. -/
theorem reject (E : Nat → Nat → Prop) [DecidableRel E] (Z : Nat → Nat)
    (s t : Nat) (e : E s t) :
    u t < RecordCaps.cap E Z u (List.range t) s ↔ Drop (E s) u (Z s) t := by
  obtain ⟨ceiling,bound⟩ := RecordCaps.ceiling E Z u (List.range t) s
  constructor
  · intro lt
    exact ⟨e,by omega,fun j jt ej => Nat.lt_of_lt_of_le lt (bound j (List.mem_range.mpr jt) ej)⟩
  · rintro ⟨_,lt,all⟩
    by_cases m : RecordCaps.cap E Z u (List.range t) s < Z s
    · obtain ⟨i,mem,g,eq⟩ := RecordCaps.origin E Z u _ _ m
      rw [← eq]
      exact all i (List.mem_range.mp mem) g
    omega

open Classical in
noncomputable def front (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => front k t + if count edge u z 0 t < k ∧ Drop edge u z t then 1 else 0

theorem prefixBudget (k b : Nat) :
    front edge u z k b = min k (count edge u z 0 b) := by
  induction b with
  | zero => simp [front,count]
  | succ t ih =>
    rw [front,ih,count]
    by_cases h : Drop edge u z t
    · simp [h]; split <;> omega
    · simp [h]

/-- Every omitted contact surviving both ends has many strict drops
on both sides. A witness cannot be a drop itself. -/
theorem middle {c k b t} (p : Peel edge u z k b c)
    (h : z ≤ u t) (left : ¬ count edge u z 0 t < k) (right : ¬ Active c t) :
    k ≤ count edge u z 0 t ∧ k ≤ count edge u z (t+1) b := by
  have no : ¬ Drop edge u z t := fun d => Nat.not_lt_of_ge h d.2.1
  rw [window _ _ _ p] at right
  have eq : count edge u z t b = count edge u z (t+1) b := by
    clear right p
    induction b with
    | zero => rfl
    | succ i ih =>
      rw [count,count,ih]
      by_cases e : t = i
      · subst i; simp [no]
      have iff : t ≤ i ↔ t+1 ≤ i := by omega
      by_cases d : Drop edge u z i
      · simp [d]; split <;> split <;> omega
      · simp [d]
  omega

end LinearMatroid.CapWindows
