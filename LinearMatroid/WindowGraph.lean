import Std

/-! Connectivity for all pairs of prefix cutoffs. A graph is indexed
by the two shore orders. We use agreement across cuts for connectivity. -/
namespace LinearMatroid.WindowGraph

abbrev V := Sum Nat Nat
abbrev Edge := Nat × Nat
abbrev Graph := Edge → Prop
def inside (f e : Edge) := f.1 ≤ e.1 ∧ f.2 ≤ e.2
def rect (G : Graph) (e : Edge) : Graph := fun f => G f ∧ inside f e
def before (G : Graph) (e : Edge) : Graph := fun f => rect G e f ∧ f ≠ e
def respects (G : Graph) (c : V → Prop) :=
  ∀ f, G f → (c (.inl f.1) ↔ c (.inr f.2))
def link (G : Graph) (x y : V) :=
  ∀ c, respects G c → (c x ↔ c y)
def core (G : Graph) : Graph := fun e =>
  G e ∧ ¬link (before G e) (.inl e.1) (.inr e.2)

theorem sufficient (G : Graph) (w : Edge) (c : V → Prop)
    (h : respects (rect (core G) w) c) (e : Edge) (he : rect G w e) :
    c (.inl e.1) ↔ c (.inr e.2) := by
  by_cases a : link (before G e) (.inl e.1) (.inr e.2)
  · apply a c
    intro f hf
    apply sufficient G w c h f
    exact ⟨hf.1.1, Nat.le_trans hf.1.2.1 he.2.1, Nat.le_trans hf.1.2.2 he.2.2⟩
  exact h e ⟨⟨he.1,a⟩,he.2⟩
termination_by e.1 + e.2
decreasing_by
  obtain ⟨⟨_,l,r⟩,ne⟩ := hf
  apply Nat.lt_of_le_of_ne (Nat.add_le_add l r)
  intro eq
  exact ne (Prod.ext (by omega) (by omega))

theorem necessary (G H : Graph) (sub : ∀ f, H f → G f)
    (h : ∀ w c, respects (rect H w) c → respects (rect G w) c)
    (e : Edge) (a : core G e) : H e := by
  apply Classical.byContradiction
  intro no
  apply a.2
  intro c hc
  apply h e c _ e ⟨a.1, Nat.le_refl _, Nat.le_refl _⟩
  intro f hf
  exact hc f ⟨⟨sub _ hf.1,hf.2⟩,fun eq => no (eq ▸ hf.1)⟩

noncomputable def mass (vs : List V) (p : V → Prop) : Nat := by
  classical
  exact (vs.filter (fun v => decide (p v))).length

theorem unionBound (vs : List V) (p q r : V → Prop)
    (dis : ∀ v, p v → q v → False) (sub : ∀ v, p v ∨ q v → r v) :
    mass vs p + mass vs q ≤ mass vs r := by
  classical
  induction vs with
  | nil => simp [mass]
  | cons v vs ih =>
    unfold mass at *
    have := dis v
    have := sub v
    by_cases a : p v <;> by_cases b : q v <;> by_cases d : r v <;>
      simp [a,b,d] <;> first | omega | grind

noncomputable def size (vs : List V) (G : Graph) (x : V) := mass vs (link G x)

theorem growth (vs : List V) (G : Graph) (e : Edge) (he : core G e)
    (D : Graph) (sub : ∀ f, rect G e f → D f)
    (x : V) (hx : x = .inl e.1 ∨ x = .inr e.2) :
    size vs (before G e) (.inl e.1) + size vs (before G e) (.inr e.2) ≤
      size vs D x := by
  apply unionBound
  · intro v a b
    exact he.2 (fun c h => (a c h).trans (b c h).symm)
  intro v a c h
  have eq := h e (sub e ⟨he.1,Nat.le_refl _,Nat.le_refl _⟩)
  have t : respects (before G e) c := fun f k => h f (sub f k.1)
  rcases hx with rfl|rfl <;> rcases a with a|a <;> specialize a c t <;> grind

def put (s : V → Nat) (u : V) (k : Nat) (x : V) := if x = u then k else s x

theorem bump (vs : List V) (s : V → Nat) (u : V) (k : Nat)
    (nd : vs.Nodup) (mem : u ∈ vs) :
    (vs.map (put s u k)).prod * s u = (vs.map s).prod * k := by
  induction vs with
  | nil => simp at mem
  | cons v vs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · have eq : vs.map (put s u k) = vs.map s :=
        List.map_congr_left (fun x hx => ite_eq_right (by grind))
      rw [eq,show put s u k u = k by simp [put]]
      ac_rfl
    rw [show put s u k v = s v by simp [put,show v ≠ u by grind],
        Nat.mul_assoc,ih nd m,Nat.mul_assoc]

theorem square (a b : Nat) : 4 * (a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with h|h
  · have t := Nat.mul_le_mul_left (b-a) h
    have u := Nat.mul_le_mul_right b h
    have v := Nat.mul_le_mul_right a h
    simp only [Nat.sub_mul,Nat.add_mul,Nat.mul_add,Nat.mul_comm b a] at *
    omega
  · have t := Nat.mul_le_mul_left (a-b) h
    have u := Nat.mul_le_mul_right b h
    have v := Nat.mul_le_mul_right a h
    simp only [Nat.sub_mul,Nat.add_mul,Nat.mul_add,Nat.mul_comm b a] at *
    omega

theorem four (vs : List V) (s : V → Nat) (u v : V) (k : Nat)
    (nd : vs.Nodup) (hu : u ∈ vs) (hv : v ∈ vs) (ne : v ≠ u)
    (pos : ∀ x, 0 < s x) (big : s u + s v ≤ k) :
    4 * (vs.map s).prod ≤ (vs.map (put (put s u k) v k)).prod := by
  have t := bump vs (put s u k) v k nd hv
  rw [show put s u k v = s v by simp [put,ne]] at t
  have am := Nat.le_trans (square _ _) (Nat.mul_le_mul big big)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos v) (pos u))
  rw [← Nat.mul_assoc _ (s v),← Nat.mul_assoc _ (s v),t,Nat.mul_right_comm _ k (s u),bump vs s u k nd hu]
  calc
    _ = (vs.map s).prod * (4 * (s u * s v)) := by ac_rfl
    _ ≤ _ := by rw [Nat.mul_assoc _ k k]; exact Nat.mul_le_mul_left _ am

theorem positive (vs : List V) (G : Graph) (x : V) (hx : x ∈ vs) :
    0 < size vs G x := by
  classical
  unfold size mass
  apply List.length_pos_of_mem (a := x)
  exact List.mem_filter.mpr ⟨hx,decide_eq_true (fun _ _ => Iff.rfl)⟩

def endpt (e : Edge) (x : V) := x = .inl e.1 ∨ x = .inr e.2
def earlier (e f : Edge) := e ≠ f ∧ e.1 + e.2 ≤ f.1 + f.2

theorem ledger (vs : List V) (nd : vs.Nodup) (G : Graph) (es : List Edge)
    (ok : ∀ e ∈ es, core G e ∧ Sum.inl e.1 ∈ vs ∧ Sum.inr e.2 ∈ vs)
    (ord : es.Pairwise earlier)
    (s : V → Nat) (pos : ∀ x, 0 < s x)
    (fin : ∀ x ∈ vs, s x ≤ size vs G x)
    (inv : ∀ e ∈ es, ∀ x, endpt e x → s x ≤ size vs (before G e) x) :
    4 ^ es.length * (vs.map s).prod ≤ (vs.map (size vs G)).prod := by
  induction es generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
    clear ok ord inv nd
    generalize size vs G = g at *
    induction vs with
    | nil => exact Nat.le_refl _
    | cons a vs ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (fin a (by simp)) (ih (fun x hx => fin x (by simp [hx])))
  | cons e es ih =>
    obtain ⟨he,hu,hv⟩ := ok e (by simp)
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    let u : V := .inl e.1
    let v : V := .inr e.2
    let k := s u + s v
    let t := put (put s u k) v k
    have update (x : V) (D : Graph) (sub : endpt e x → ∀ f, rect G e f → D f)
        (old : s x ≤ size vs D x) : t x ≤ size vs D x := by
      by_cases h : endpt e x
      · have a := inv e (by simp) u (.inl rfl)
        have b := inv e (by simp) v (.inr rfl)
        have eq : t x = k := by unfold endpt at h; simp [t,put,u,v]; grind
        rw [eq]
        exact Nat.le_trans (Nat.add_le_add a b) (growth vs G e he D (sub h) x h)
      unfold endpt at h
      simp [t,put,u,v,show x ≠ .inl e.1 by grind,show x ≠ .inr e.2 by grind,old]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (four vs s u v k nd hu hv (by simp [u,v]) pos (Nat.le_refl _)))
    apply ih (fun f hf => ok f (by simp [hf])) rest t
    · intro x
      unfold t put k
      split
      · exact Nat.add_pos_left (pos _) _
      split
      · exact Nat.add_pos_left (pos _) _
      exact pos _
    · exact fun x hx => update x G (fun _ _ h => h.1) (fin x hx)
    intro f hf x hx
    apply update x _ _ (inv f (by simp [hf]) x hx)
    intro h g hg
    obtain ⟨ne,le⟩ := first f hf
    obtain ⟨a,l,r⟩ := hg
    have lt : e.1 < f.1 ∨ e.2 < f.2 := by
      by_cases b : e.1 < f.1
      · exact .inl b
      exact .inr (by apply Nat.lt_of_not_ge; intro z; exact ne (Prod.ext (by omega) (by omega)))
    unfold endpt at h hx
    have same : e.1 = f.1 ∨ e.2 = f.2 := by grind
    exact ⟨⟨a,by unfold inside; omega⟩,by intro eq; subst g; omega⟩

theorem bound (vs : List V) (nd : vs.Nodup) (G : Graph) (es : List Edge)
    (ok : ∀ e ∈ es, core G e ∧ Sum.inl e.1 ∈ vs ∧ Sum.inr e.2 ∈ vs)
    (ord : es.Pairwise earlier) :
    4 ^ es.length ≤ (vs.map (size vs G)).prod := by
  have h := ledger vs nd G es ok ord (fun _ => 1) (by simp) (positive vs G)
    (by
      intro e he x hx
      obtain ⟨_,a,b⟩ := ok e he
      apply positive
      rcases hx with rfl|rfl <;> assumption)
  have eq : (vs.map (fun _ => (1 : Nat))).prod = 1 := by
    clear h ok nd
    induction vs <;> simp_all
  rwa [eq,Nat.mul_one] at h

def powers (m : Nat) : Graph := fun e => ∃ k : Nat, e.1 + e.2 + 2^k = m

theorem opposite (i d : Nat) (hd : 0 < d) : i % (d+d) ≠ (i+d) % (d+d) := by
  have h := Nat.mod_lt i (show 0 < d+d by omega)
  rw [Nat.add_mod i d, Nat.mod_eq_of_lt (show d < d+d by omega)]
  by_cases a : i % (d+d) + d < d+d
  · rw [Nat.mod_eq_of_lt a]; omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt a),Nat.mod_eq_of_lt (by omega : i % (d+d) + d - (d+d) < d+d)]
  omega

theorem indispensable (m : Nat) (e : Edge) (h : powers m e) : core (powers m) e := by
  refine ⟨h,?_⟩
  obtain ⟨k,hk⟩ := h
  let d := 2^k
  let color : V → Nat := Sum.elim (fun i => i % (d+d)) (fun j => (m-j) % (d+d))
  intro path
  have cut : respects (before (powers m) e) (fun v => color v = color (.inl e.1)) := by
    intro f hf
    obtain ⟨⟨⟨l,hl⟩,a,b⟩,ne⟩ := hf
    have lt : k + 1 ≤ l := by
      apply Nat.lt_of_not_ge
      intro le
      have := Nat.pow_le_pow_right (by decide : 2 > 0) le
      exact ne (Prod.ext (by omega) (by omega))
    have eq : m - f.2 = f.1 + (d+d)*2^(l-(k+1)) := by
      rw [show d+d = 2^(k+1) by simp [d,Nat.pow_succ,Nat.mul_two],
        ← Nat.pow_add,Nat.add_sub_of_le lt]
      rw [← hl,Nat.add_right_comm,Nat.add_sub_cancel]
    simp [color,eq,Nat.add_mul_mod_self_left]
  have bad := (path _ cut).mp rfl
  have eq : m - e.2 = e.1 + d := by unfold d; rw [← hk,Nat.add_right_comm,Nat.add_sub_cancel]
  exact opposite e.1 d (Nat.pow_pos (by decide : 0 < 2)) (by simpa [color,eq] using bad.symm)

end LinearMatroid.WindowGraph
