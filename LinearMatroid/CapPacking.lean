import LinearMatroid.RecordCaps

/-! Greedy stabbing of cap intervals and distinct cut tokens for
every rejected representative. -/
namespace LinearMatroid.CapPacking

structure Window where
  lo : Nat
  hi : Nat

def Apart (x y : Window) := y.hi < x.lo

/-- Input sorted by decreasing cap. Output windows supply the
descending list of predictions by their left endpoints. -/
theorem pack (xs : List Window)
    (valid : ∀ x ∈ xs, x.lo ≤ x.hi)
    (sorted : xs.Pairwise (fun x y => y.lo ≤ x.lo)) :
    ∃ ys : List Window, ys ⊆ xs ∧ ys.Pairwise Apart ∧
      ∀ x ∈ xs, ∃ y ∈ ys, x.lo ≤ y.lo ∧ y.lo ≤ x.hi := by
  match xs with
  | [] => exact ⟨[],by simp⟩
  | x :: rest =>
    obtain ⟨h,ord⟩ := List.pairwise_cons.mp sorted
    let tail := rest.filter (fun y => decide (y.hi < x.lo))
    have sub : tail ⊆ rest := fun _ h => (List.mem_filter.mp h).1
    obtain ⟨ys,inc,sep,hit⟩ := pack tail
      (fun z hz => valid z (List.mem_cons_of_mem _ (sub hz))) (ord.filter _)
    refine ⟨x::ys,?_,List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · simp
      · exact List.mem_cons_of_mem _ (sub (inc m))
    · intro z hz
      unfold Apart; exact of_decide_eq_true (List.mem_filter.mp (inc hz)).2
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ⟨z,by simp,Nat.le_refl _,valid z (by simp)⟩
      by_cases small : z.hi < x.lo
      · obtain ⟨y,hy,a,b⟩ := hit z (by simp [tail,m,small])
        exact ⟨y,List.mem_cons_of_mem _ hy,a,b⟩
      · exact ⟨x,by simp,h z m,by omega⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun y : Window => decide (y.hi < x.lo)) rest
  simp only [List.length_cons]
  omega

structure Rejection where
  src : Nat
  tgt : Nat
  cap : Nat
  offer : Nat
  upper : Nat
  cut : Nat

def Valid (r : Rejection) :=
  r.upper < r.cut ∧ r.cut ≤ r.offer

def Compatible (a b : Rejection) :=
  (a.src = b.src → b.cap ≤ a.upper) ∧
  (a.tgt = b.tgt → b.offer < a.cap)

abbrev Token := Bool × Nat × Nat

def token (r : Rejection) : Token :=
  if r.cut ≤ r.cap then (true,r.src,r.cut) else (false,r.tgt,r.cut)

theorem distinct {a b : Rejection} (va : Valid a) (vb : Valid b)
    (pair : Compatible a b) : token a ≠ token b := by
  unfold Valid at va vb
  unfold Compatible at pair
  unfold token
  split <;> split <;> simp <;> grind

theorem bill (rs : List Rejection) (tokens : List Token)
    (valid : ∀ r ∈ rs, Valid r)
    (pairs : rs.Pairwise Compatible)
    (cover : ∀ r ∈ rs, token r ∈ tokens) :
    rs.length ≤ tokens.length := by
  have nd : (rs.map token).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    clear cover
    induction rs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h,t⟩ := List.pairwise_cons.mp pairs
      simp only [List.forall_mem_cons] at valid
      exact List.pairwise_cons.mpr ⟨fun y hy =>
        distinct valid.1 (valid.2 y hy) (h y hy), ih valid.2 t⟩
  have sub : rs.map token ⊆ tokens := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact cover r hr
  simpa using nd.length_le_of_subset sub

end LinearMatroid.CapPacking

namespace LinearMatroid.CapPacking

/-- One list of split points per leaf. -/
def path : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | h+1, base, x =>
    let v := base + 2^h
    v :: path h (if x < v then base else v) x

theorem path_length (h base x : Nat) : (path h base x).length = h := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih => simp [path,ih]

theorem shared (h base x y : Nat) (lo : base ≤ x) (lt : x < y)
    (hi : y < base + 2^h) :
    ∃ v ∈ path h base x, v ∈ path h base y ∧ x < v ∧ v ≤ y := by
  induction h generalizing base with
  | zero => simp at hi; omega
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    let v := base + 2^h
    by_cases a : x < v
    · by_cases b : y < v
      · obtain ⟨u,hx,hy,f⟩ := ih base lo b
        exact ⟨u,by simp [path, show x < base+2^h from a,hx],
          by simp [path,show y < base+2^h from b,hy],f⟩
      · exact ⟨v,by simp [path,v],by simp [path,v],a,by omega⟩
    · have b : ¬ y < v := by omega
      obtain ⟨u,hx,hy,f⟩ := ih v (by omega) (by unfold v; omega)
      exact ⟨u,by unfold v at a hx; simp [path,a,hx],
        by unfold v at b hy; simp [path,b,hy],f⟩

end LinearMatroid.CapPacking
