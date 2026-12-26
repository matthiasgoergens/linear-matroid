import Std

/-! A short description of enough probes to certify the non-mutual
edges of an exchange graph. See MUTUAL_BRACKET.md. -/
namespace LinearMatroid.MutualBracket
variable {α : Type} [DecidableEq α]

abbrev Edge (α : Type) := α × α
abbrev Plan (α : Type) := List (α × Edge α)

/-- The word is read only at edges whose two endpoints are live. -/
inductive Word (α : Type) where
  | done
  | left (w : Word α)
  | right (w : Word α)
  | pass (w : Word α)

def wins : Word α → Nat
  | .done => 0
  | .left w | .right w => wins w + 1
  | .pass w => wins w

def skips : Word α → Nat
  | .done => 0
  | .left w | .right w => skips w
  | .pass w => skips w + 1

variable {σ : Type}

structure Machine (α σ : Type) where
  known : σ → Edge α → Bool
  add : σ → Edge α → σ

def decode (M : Machine α σ) : List (Edge α) → List α → σ → Word α → Plan α
  | [], _, _, _ => []
  | e::es, V, s, w =>
    if e.1 ∈ V ∧ e.2 ∈ V ∧ M.known s e = false then
      match w with
      | .done => []
      | .left u => (e.1,e)::decode M es (V.erase e.1) s u
      | .right u => (e.2,e)::decode M es (V.erase e.2) s u
      | .pass u => decode M es V (M.add s e) u
    else decode M es V s w

def useAt (L U : α → Nat) (v : α) (a e : Edge α) :=
  (v = a.1 ∧ a.1 = e.1 ∧ L a.2 ≤ L e.2) ∨
  (v = a.2 ∧ a.2 = e.2 ∧ U e.1 ≤ U a.1)

def safe (t L U : α → Nat) (v : α) (a : Edge α) :=
  (v = a.1 → t v ≤ L a.2) ∧ (v = a.2 → U a.1 ≤ t v)

def hole (t L U : α → Nat) (e : Edge α) : Bool :=
  decide (L e.2 < t e.1 ∧ t e.2 < U e.1)

def Ordered (L U : α → Nat) (es : List (Edge α)) :=
  es.Pairwise fun a e => (a.1 = e.1 → L a.2 ≤ L e.2) ∧ (a.2 = e.2 → U e.1 ≤ U a.1)

omit [DecidableEq α] in
/-- Sound tests at earlier edges still imply the desired inequality. -/
theorem certify {t L U : α → Nat} {v : α} {a e : Edge α}
    (h : useAt L U v a e) (ok : safe t L U v a)
    (lo : L e.2 < t e.2) (hi : t e.1 < U e.1) : t e.1 < t e.2 := by
  rcases h with ⟨rfl,p,q⟩|⟨rfl,p,q⟩
  · exact Nat.lt_of_le_of_lt (by rw [← p]; exact Nat.le_trans (ok.1 rfl) q) lo
  · exact Nat.lt_of_lt_of_le hi (by rw [← p]; exact Nat.le_trans q (ok.2 rfl))

def Covers (bad : Edge α → Bool) (t L U : α → Nat) (es : List (Edge α)) (V : List α) (P : Plan α) :=
  ∀ e ∈ es, e.1 ∈ V → e.2 ∈ V → bad e = false →
    ∃ v a, (v,a) ∈ P ∧ safe t L U v a ∧ useAt L U v a e

/-- Safe states may skip edges for free only inside the tolerated set.
At an unrecognised mutual edge the transition spends one unit. -/
theorem sweep (t L U : α → Nat) (M : Machine α σ)
    (bad : Edge α → Bool) (valid : σ → Prop) (budget : σ → Nat)
    (sound : ∀ s, valid s → ∀ e, M.known s e = true → bad e = true)
    (step : ∀ s, valid s → ∀ e, M.known s e = false → hole t L U e = true →
      bad e = true ∧ valid (M.add s e) ∧ budget (M.add s e) < budget s)
    (s : σ) (hs : valid s) (es : List (Edge α)) (V : List α)
    (ordered : Ordered L U es) (distinct : ∀ e ∈ es, ∀ f ∈ es, e.1 ≠ f.2)
    (nd : V.Nodup) :
    ∃ w, wins w ≤ V.length ∧ skips w ≤ budget s ∧
      Covers bad t L U es V (decode M es V s w) := by
  induction es generalizing V s with
  | nil => exact ⟨.done,by simp [wins],by simp [skips],by simp [Covers]⟩
  | cons a es ih =>
    obtain ⟨earlier,rest⟩ := List.pairwise_cons.mp ordered
    have ne := distinct a (by simp) a (by simp)
    have smaller (W : List α) (hw : W.Nodup) :=
      ih s hs W rest (fun e h f k => distinct e (by simp [h]) f (by simp [k])) hw
    by_cases live : a.1 ∈ V ∧ a.2 ∈ V ∧ M.known s a = false
    · have take (v : α) (hv : v ∈ V) (ok : safe t L U v a)
          (side : v = a.1 ∨ v = a.2)
          (bip : ∀ e ∈ es, v = e.1 ∨ v = e.2 → useAt L U v a e) :
          ∃ u, wins u + 1 ≤ V.length ∧ skips u ≤ budget s ∧
          Covers bad t L U (a::es) V ((v,a)::decode M es (V.erase v) s u) := by
        obtain ⟨u,b,c,k⟩ := smaller (V.erase v) (nd.erase v)
        have := List.length_erase_of_mem hv
        have : 0 < V.length := List.length_pos_of_mem hv
        refine ⟨u,by omega,by omega,?_⟩
        intro e he l r f
        rcases List.mem_cons.mp he with rfl|m
        · exact ⟨v,e,by simp,ok,by unfold useAt; grind⟩
        by_cases touched : v = e.1 ∨ v = e.2
        · exact ⟨v,a,by simp,ok,bip e m touched⟩
        obtain ⟨x,z,mz,s,h⟩ := k e m (by rw [nd.mem_erase_iff]; grind)
          (by rw [nd.mem_erase_iff]; grind) f
        exact ⟨x,z,List.mem_cons_of_mem _ mz,s,h⟩
      by_cases l : t a.1 ≤ L a.2
      · obtain ⟨u,b,c,k⟩ := take a.1 live.1 ⟨fun _ => l,by grind⟩ (.inl rfl) (by
          intro e m touch
          have := distinct a (by simp) e (by simp [m])
          have eq := touch.resolve_right this
          exact .inl ⟨rfl,eq,(earlier e m).1 eq⟩)
        exact ⟨.left u,b,c,by simpa only [decode,live.1,live.2.1,live.2.2,and_self,ite_true] using k⟩
      by_cases r : U a.1 ≤ t a.2
      · obtain ⟨u,b,c,k⟩ := take a.2 live.2.1 ⟨by grind,fun _ => r⟩ (.inr rfl) (by
          intro e m touch
          have := distinct e (by simp [m]) a (by simp)
          have eq := touch.resolve_left (Ne.symm this)
          exact .inr ⟨rfl,eq,(earlier e m).2 eq⟩)
        exact ⟨.right u,b,c,by simpa only [decode,live.1,live.2.1,live.2.2,and_self,ite_true] using k⟩
      have miss : hole t L U a = true := by simp [hole]; omega
      obtain ⟨badA,ok,lt⟩ := step s hs a live.2.2 miss
      obtain ⟨u,b,c,k⟩ := ih (M.add s a) ok V rest
        (fun e h f j => distinct e (by simp [h]) f (by simp [j])) nd
      refine ⟨.pass u,b,Nat.lt_of_le_of_lt c lt,?_⟩
      simp only [decode,live.1,live.2.1,live.2.2,and_self,ite_true]
      intro e he l r f
      exact k e ((List.mem_cons.mp he).resolve_left (by grind)) l r f
    · obtain ⟨u,b,c,k⟩ := smaller V nd
      refine ⟨u,b,by omega,?_⟩
      have trusted := sound s hs a
      simp only [decode,live,ite_false]
      intro e he l r f
      exact k e ((List.mem_cons.mp he).resolve_left (by grind)) l r f
end LinearMatroid.MutualBracket
