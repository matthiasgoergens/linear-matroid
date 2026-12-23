import LinearMatroid.Online

/-! Compose an arbitrary number of observations. Each epoch supplies
the current binomial layout. Only the offline and selection decision
tree depths enter the cost here. Forest maintenance is separate. -/
namespace LinearMatroid.Decision
open Sync Sync.Sweep

abbrev Block := Epoch × List Layer
def mods (e : Block) := e.1.1
def changes (es : List Block) := (es.map (fun e => (mods e).length)).sum
def requests (es : List Block) := (es.map (fun e => pops (mods e))).sum

noncomputable def update (rs : List Layer) (q : Bag) (ops : List Sync.Mod) : Contents :=
  let out := remove rs (delta q.length ops)
  ⟨out.live ++ (evaluate ops).live,out.deleted⟩

noncomputable def next (s : Contents) (e : Block) :=
  observe (update e.2) s e.1

noncomputable def trace (s : Contents) : List Block → List Bag × Contents
  | [] => ([],s)
  | e::es =>
    let r := next s e
    let z := trace r.2 es
    (r.1 :: z.1,z.2)

def Legal (s : Contents) : List Block → Prop
  | [] => True
  | e::es => Layout (s.live ++ (evaluate (mods e)).deleted) e.2 ∧ Legal (next s e).2 es

noncomputable def batches (s : Contents) : List Block → List (Nat × List Layer)
  | [] => []
  | e::es => (delta s.live.length (mods e), e.2) :: batches (next s e).2 es

theorem one_observation {s u : Contents} (h : Same s u) (e : Block)
    (lay : Layout (s.live ++ (evaluate (mods e)).deleted) e.2) :
    (next s e).1.Perm (observe run u e.1).1 ∧
    Same (next s e).2 (observe run u e.1).2 := by
  rcases e with ⟨⟨ops,query⟩,rs⟩
  have a : Same (update rs s.live ops) (run s.live ops) := epoch _ _ lay
  have b := run_perm h.1 ops
  have live := a.1.trans b.1
  have del := (a.2.trans b.2).append h.2
  cases query with
  | reveal => exact ⟨del,live,.refl _⟩
  | findMin =>
    refine ⟨perm_of_low ?_,live,del⟩
    intro t
    change low t (cut (update rs s.live ops).live 1).deleted =
      low t (cut (run u.live ops).live 1).deleted
    rw [(low_cut _ _ t).2,(low_cut (run u.live ops).live 1 t).2,low_perm live]

theorem observations {s u : Contents} {es : List Block} (h : Same s u)
    (legal : Legal s es) :
    SameReports (trace s es).1 (report run u (es.map Prod.fst)).1 ∧
    Same (trace s es).2 (report run u (es.map Prod.fst)).2 := by
  induction es generalizing s u with
  | nil => exact ⟨.nil,h⟩
  | cons e es ih =>
    obtain ⟨heads,st⟩ := one_observation h e legal.1
    obtain ⟨tails,fin⟩ := ih st legal.2
    exact ⟨.cons heads tails,fin⟩

private theorem sizes_bound (ops : List Sync.Mod) (c : Nat × Nat) :
    (ops.foldl sizes c).1 ≤ c.1 + ops.length ∧
    (ops.foldl sizes c).2 ≤ c.2 + pops ops := by
  induction ops generalizing c with
  | nil => simp [pops]
  | cons op ops ih =>
    specialize ih (sizes c op)
    cases op <;> simp [sizes,pops] at * <;> omega

private theorem old_size (q : Bag) (ops : List Sync.Mod) :
    (run q ops).live.length ≤ q.length + ops.length := by
  have := sizes_bound ops (counts ⟨q,[]⟩)
  rw [←run_counts] at this
  exact this.1

theorem accounting {s : Contents} {es : List Block} {n : Nat} (legal : Legal s es)
    (cap : s.live.length + changes es ≤ n) :
    (batches s es).length = es.length ∧ (deletions (batches s es)).sum ≤ requests es ∧
    ∀ p ∈ batches s es, Heap p.2 ∧ (nodes p.2).length ≤ n := by
  induction es generalizing s with
  | nil => simp [batches,deletions,requests]
  | cons e es ih =>
    have lay := legal.1
    have obs := (one_observation (same_refl s) e lay).2.1.length_eq
    have eq : (observe run s e.1).2.live = (run s.live (mods e)).live := by
      rcases e with ⟨⟨ops,query⟩,rs⟩
      cases query <;> rfl
    rw [eq] at obs
    have live := old_size s.live (mods e)
    change s.live.length + ((mods e).length + changes es) ≤ n at cap
    obtain ⟨hl,hd,hp⟩ := ih legal.2 (by omega)
    rw [batches,List.length_cons,hl,List.length_cons,List.forall_mem_cons]
    have pd : delta s.live.length (mods e) ≤ pops (mods e) := by
      simpa [delta] using (sizes_bound (mods e) (s.live.length,0)).2
    have ld : (evaluate (mods e)).deleted.length ≤ (mods e).length := by
      rw [(evaluate_correct _).2.length_eq,run_delta]
      have z : delta 0 (mods e) ≤ pops (mods e) := by
        simpa [delta] using (sizes_bound (mods e) (0,0)).2
      exact Nat.le_trans z (List.length_filter_le _ _)
    refine ⟨rfl,Nat.add_le_add pd hd,⟨lay.1,?_⟩,hp⟩
    change (nodes e.2).length ≤ n
    rw [lay.2.length_eq,List.length_append]
    omega

noncomputable def bufferCost (es : List Block) :=
  (es.map (fun e => depth (tree _ (numbered (mods e)).1))).sum

private theorem buffer_le (es : List Block) : bufferCost es ≤ 4096*changes es := by
  induction es with
  | nil => simp [bufferCost]
  | cons e es ih =>
    have n (ops : List Sync.Mod) : (Residual.keys (shape ops)).length ≤ ops.length := by
      induction ops with
      | nil => simp [shape]
      | cons a ops ih => cases a <;> simp [shape] <;> omega
    have d := (Classical.choose_spec (offline _ (numbered (mods e)).1)).2.1
    have := n (mods e)
    change depth (tree _ (numbered (mods e)).1) ≤ _ at d
    change depth (tree _ (numbered (mods e)).1) + bufferCost es ≤
      4096*((mods e).length + changes es)
    omega

theorem comparison_calls {es : List Block} (legal : Legal ⟨[],[]⟩ es) :
    bufferCost es + ((batches ⟨[],[]⟩ es).map (fun p => calls p.1 p.2)).sum ≤
    20480*changes es + 16384*(requests es * (2 + es.length.log2)) := by
  obtain ⟨len,ds,ok⟩ := accounting (n := changes es) legal (by simp)
  have cost := all_calls _ _ ok
  rw [len] at cost
  have := Nat.mul_le_mul_right (2 + es.length.log2) ds
  have := buffer_le es
  omega

end LinearMatroid.Decision
