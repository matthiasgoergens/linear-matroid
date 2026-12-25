import LinearMatroid.CutFamily
import LinearMatroid.TrackedExchange

namespace LinearMatroid.CutFamily
open Runnable Runnable.ExchangeCuts CutFollow

variable {d s : Nat} {z : List (List Nat)} {C g : List Nat} {lo hi : Nat}

def edge (d s x y : Nat) :=
  winner d s x = true ∧ winner d s y = false ∧ home d s x ≤ home d s y

theorem lawful (d s : Nat) : Lawful (pub d s).r :=
  HomeQuota.lawful _ _ _ List.nodup_range

theorem start (d s : Nat) : Tracked (pub d s).r (edge d s) [] (E d s) := by
  have nd : (E d s).Nodup := List.nodup_range
  have nb : (B d s).Nodup := List.Pairwise.filter _ nd
  have sub : B d s ⊆ E d s := fun _ h => (List.mem_filter.mp h).1
  refine ⟨nd,B d s,HomeQuota.basis _ _ _ nd nb sub,?_⟩
  intro x y
  rw [show (pub d s).r = HomeQuota.rank (home d s) (E d s) (B d s) by rfl,
      HomeQuota.exchange _ _ _ nd nb sub]
  simp only [B,List.mem_filter,edge]
  grind

def Contains (d s : Nat) (z : List (List Nat)) (g : List Nat) (lo hi : Nat) :=
  ∀ a, lo ≤ a * W d s → a * W d s + W d s ≤ hi →
    ∀ x, home d s x = a → lo ≤ pos d s z x → pos d s z x < hi → x ∈ g

structure Good (d s : Nat) (z : List (List Nat)) (C g : List Nat) (lo hi : Nat) : Prop where
  tracked : Tracked (pub d s).r (edge d s) C g
  sub : g ⊆ E d s
  inside : ∀ x ∈ g, lo ≤ pos d s z x ∧ pos d s z x < hi
  all : Contains d s z g lo hi

private theorem endpoints (hd : 0 < d) (hs : 0 < s) (a : Nat) :
    winner d s ((pub d s).low a) = true ∧ winner d s ((pub d s).high a) = false ∧
    home d s ((pub d s).low a) = a ∧ home d s ((pub d s).high a) = a := by
  have mp := mpos hd hs
  have wp : 0 < W d s := by rw [W_eq]; omega
  have low := lab_spec (d := d) (s := s) a 0 wp
  have high := lab_spec (d := d) (s := s) a (W d s - 1) (by omega)
  have out := res_of (d := d) (s := s) a (W d s - 1) (by omega)
    (Or.inr (by rw [W_eq]; omega))
  simp only [Nat.add_zero] at low
  refine ⟨?_,?_,low.1,high.1⟩
  · simp [pub,winner,low.2,mp]
  · simp [pub,winner,out,high.2,show ¬W d s - 1 < 4 * m d s by rw [W_eq]; omega]

/-- Every intact home is joined to the tracked one. The first
resident wins and the last loses, so one cross edge always works. -/
theorem retain (hd : 0 < d) (hs : 0 < s) (h : Good d s z C g lo hi)
    {c : List Nat} (hc : c ∈ components (pub d s).r C g)
    (a : Nat) (ha : (pub d s).low a ∈ c)
    (la : lo ≤ a * W d s) (ua : a * W d s + W d s ≤ hi) :
    Good d s z C c lo hi := by
  obtain ⟨track,sub,join⟩ := h.tracked.component (lawful d s) hc
  refine ⟨track,List.Subset.trans sub h.sub,fun x hx => h.inside x (sub hx),?_⟩
  let l := (pub d s).low
  let u := (pub d s).high
  have loc (b : Nat) (lb : lo ≤ b * W d s) (ub : b * W d s + W d s ≤ hi) :
      l b ∈ g ∧ u b ∈ g := by
    have low : pos d s z (l b) = b * W d s := lowPos hd hs z b
    have high : pos d s z (u b) + 1 = b * W d s + W d s := highPos hd hs z b
    have wp : 0 < W d s := by have := mpos hd hs; rw [W_eq]; omega
    have ends := endpoints hd hs b
    exact ⟨h.all b lb ub _ ends.2.2.1 (by change lo ≤ pos d s z (l b); omega)
      (by change pos d s z (l b) < hi; omega),
      h.all b lb ub _ ends.2.2.2 (by change lo ≤ pos d s z (u b); omega)
      (by change pos d s z (u b) < hi; omega)⟩
  have link (i j : Nat) (li : l i ∈ g) (uj : u j ∈ g) (ij : i ≤ j) :
      l i ∈ c ↔ u j ∈ c := by
    obtain ⟨win,_,homeL,_⟩ := endpoints hd hs i
    obtain ⟨_,lose,_,homeU⟩ := endpoints hd hs j
    exact join _ li _ uj ⟨win,lose,by unfold l u; rw [homeL,homeU]; exact ij⟩
  intro b lb ub x bx low high
  obtain ⟨al,au⟩ := loc a la ua
  obtain ⟨bl,bu⟩ := loc b lb ub
  have same := link b b bl bu (Nat.le_refl _)
  have left : l b ∈ c := by
    rcases Nat.le_total a b with ab|ba
    · exact same.mpr ((link a b al bu ab).mp ha)
    exact (link b a bl au ba).mpr ((link a a al au (Nat.le_refl _)).mp ha)
  obtain ⟨win,lose,homeL,homeU⟩ := endpoints hd hs b
  have hx := h.all b lb ub x bx low high
  cases wx : winner d s x with
  | true => exact (join x hx _ bu ⟨wx,lose,by unfold u; rw [homeU,bx]; exact Nat.le_refl _⟩).mpr (same.mp left)
  | false => exact (join _ bl x hx ⟨win,wx,by unfold l; rw [homeL,bx]; exact Nat.le_refl _⟩).mp left

def Ordered (d s : Nat) (z : List (List Nat)) :=
  ∀ x ∈ B d s, ∀ y ∈ E d s, y ∉ B d s → home d s x ≤ home d s y →
    pos d s z x < pos d s z y

theorem split (ord : Ordered d s z) (h : Good d s z C g lo hi)
    {early late : List Nat} {p : Nat} (lp : lo < p) (ph : p < hi)
    (perm : (early ++ late).Perm g)
    (eb : ∀ x ∈ early, pos d s z x < p) (lb : ∀ x ∈ late, p ≤ pos d s z x) :
    Good d s z C early lo p ∧ Good d s z (early ++ C) late p hi := by
  have el : early ⊆ g := fun _ m => perm.subset (List.mem_append.mpr (.inl m))
  have ll : late ⊆ g := fun _ m => perm.subset (List.mem_append.mpr (.inr m))
  have close : ∀ x y, edge d s x y → y ∈ early → x ∈ g → x ∈ early := by
    rintro x y ⟨win,lose,le⟩ ye xg
    have before := ord x (List.mem_filter.mpr ⟨h.sub xg,win⟩) y (h.sub (el ye))
      (fun mem => Bool.noConfusion (lose.symm.trans (List.mem_filter.mp mem).2)) le
    exact (side perm eb lb x xg).1 (Nat.lt_trans before (eb y ye))
  obtain ⟨l,u⟩ := h.tracked.cut (lawful d s) perm close
  refine ⟨⟨l,List.Subset.trans el h.sub,fun x m => ⟨(h.inside _ (el m)).1,eb x m⟩,?_⟩,
    ⟨u,List.Subset.trans ll h.sub,fun x m => ⟨lb x m,(h.inside _ (ll m)).2⟩,?_⟩⟩
  · intro a la ua x eq low high
    exact (side perm eb lb x (h.all a la (by omega) x eq low (by omega))).1 high
  intro a la ua x eq low high
  exact (side perm eb lb x (h.all a (by omega) ua x eq (by omega) high)).2 low

/-- The matroid portion of the three-candidate decoder needs only
the order on exchanges and a bound on positions. -/
theorem world (hd : 0 < d) (hs : 0 < s) (ord : Ordered d s z)
    (bound : ∀ x ∈ E d s, pos d s z x < n d s)
    {thr : Nat} (small : thr < 5 * m d s) :
    World (pub d s) (pos d s z) (W d s) thr (n d s) (E d s) (Sat d s) (Good d s z) where
  resBound := resBound hd hs z
  resIs := resIs
  lowIn := lowIn hd hs
  highIn := highIn hd hs
  lowPos := lowPos hd hs z
  highPos := highPos hd hs z
  resBig a := resBig a thr small
  inside h := h.inside
  whole := by
    intro C g lo hi h a la ua x hx
    obtain ⟨res,eq⟩ := resIs a x hx
    have range := resBound hd hs z x res
    rw [eq] at range
    exact h.all a la ua x eq (by omega) (by omega)
  sat := by
    intro C g lo hi h a la ua x sat
    exact h.all a la ua x sat.2
  left := by
    intro C g lo hi h early late p a c lp ph perm eb lb la ua hc ha
    exact retain hd hs (split ord h lp ph perm eb lb).1 hc a ha la ua
  right := by
    intro C g lo hi h early late p a c lp ph perm eb lb la ua hc ha
    exact retain hd hs (split ord h lp ph perm eb lb).2 hc a ha la ua
  root := by
    intro c hc a ua ha
    apply retain hd hs _ hc a ha (Nat.zero_le _) ua
    refine ⟨start d s,fun _ m => m,fun x hx => ⟨Nat.zero_le _,bound x hx⟩,?_⟩
    intro b _ ub x eq _ _
    have div := Nat.div_add_mod x (W d s)
    have mod := Nat.mod_lt x (show 0 < W d s by have := mpos hd hs; rw [W_eq]; omega)
    unfold home at eq
    rw [eq,Nat.mul_comm] at div
    exact List.mem_range.mpr (by omega)

end LinearMatroid.CutFamily
