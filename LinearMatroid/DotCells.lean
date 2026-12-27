import LinearMatroid.InversionMatch
import LinearMatroid.HiddenHierarchy

/-! A single canonical matching respects both inverted fundamental graphs. -/
namespace LinearMatroid.DotCells
open Classical InversionMatch LocalOrder Freeze HiddenHierarchy
variable {α : Type} {M : Rank α} {p q : Order α}

/-- On each side use fundamental supports (singleton for a basis element).
The modularity identity is just inclusion-exclusion on subsets of a basis. -/
structure Supports (M : Rank α) (p : Order α) where
  s : α → Mask α
  ins : ∀ z b, s z b → win M p b
  early : ∀ z b, s z b → p.pos b ≤ p.pos z
  span : ∀ z, M.r (add z (s z)) ≤ M.r (s z)
  modular : ∀ U V : Mask α, join U V = win M p →
    M.r U + M.r V = M.r (fun b => U b ∧ V b) + M.r (win M p)

def Respects (S : Supports M p) (q : Order α) (c : Mask α) :=
  ∀ z b, S.s z b → q.pos z < q.pos b → (c b ↔ c z)

private theorem sumPick (M : Rank α) (U V C A : Mask α)
    (cu : Sub C U) (cv : Sub C V)
    (split : ∀ z, A z → M.r (add z U) ≤ M.r U ∨ M.r (add z V) ≤ M.r V)
    (xs : List α) :
    tally (pick M U A) xs + tally (pick M V A) xs ≤ tally (pick M C A) xs := by
  induction xs with
  | nil => simp [tally]
  | cons z t ih =>
    have up (h : pick M U A z t) : pick M C A z t :=
      ⟨h.1,Rank.smaller (fun b hb => Or.imp (cu b) id hb) h.2⟩
    have vp (h : pick M V A z t) : pick M C A z t :=
      ⟨h.1,Rank.smaller (fun b hb => Or.imp (cv b) id hb) h.2⟩
    have excl (h : pick M U A z t) (k : pick M V A z t) : False :=
      (split z h.1).elim
        (fun a => Nat.not_lt_of_ge a (Rank.smaller (fun _ => Or.inl) h.2))
        (fun a => Nat.not_lt_of_ge a (Rank.smaller (fun _ => Or.inl) k.2))
    simp only [tally]
    split <;> split <;> split <;> grind

/-- Restrict a mask to the first i positions of p. -/
def pre (p : Order α) (i : Nat) (D : Mask α) : Mask α :=
  fun b => D b ∧ p.pos b < i

private theorem bump (p : Order α) (i : Nat) (D : Mask α)
    {x : α} (eq : p.pos x = i) (h : D x) :
    pre p (i+1) D = add x (pre p i D) := by
  funext b
  have e : b = x ↔ p.pos b = i := ⟨fun g => g.symm ▸ eq,fun f => p.inj (f.trans eq.symm)⟩
  simp only [pre,add]
  grind

private theorem stay (p : Order α) (i : Nat) (D : Mask α)
    (h : ∀ x, p.pos x = i → ¬D x) : pre p (i+1) D = pre p i D := by
  funext b
  have := h b
  simp only [pre]
  grind

private theorem mass (M : Rank α) (p : Order α) (i : Nat) (D : Mask α)
    (sub : Sub D (win M p)) {x : α} (eq : p.pos x = i) (h : D x) :
    M.r (pre p (i+1) D) = M.r (pre p i D) + 1 := by
  rw [bump p i D eq h]
  have a : M.r (pre p i D) < M.r (add x (pre p i D)) :=
    Rank.smaller (fun b hb => Nat.lt_of_lt_of_eq hb.2 eq.symm) (sub x h)
  have := M.step x (pre p i D)
  omega

private theorem modBasis (M : Rank α) (p : Order α) (U V : Mask α)
    (eq : join U V = win M p) : M.r U + M.r V =
    M.r (fun b => U b ∧ V b) + M.r (win M p) := by
  let W : Mask α := fun b => U b ∧ V b
  have su : Sub U (win M p) := by rw [← eq]; exact fun _ => Or.inl
  have sv : Sub V (win M p) := by rw [← eq]; exact fun _ => Or.inr
  have sw : Sub W (win M p) := fun b hb => su b hb.1
  have step (i : Nat) : M.r (pre p i U) + M.r (pre p i V) =
      M.r (pre p i W) + M.r (pre p i (win M p)) := by
    induction i with
    | zero =>
      have e (D : Mask α) : pre p 0 D = fun _ => False := by funext b; simp [pre]
      simp only [e]
    | succ i ih =>
      by_cases t : ∃ x, p.pos x = i ∧ win M p x
      · obtain ⟨x,ex,hx⟩ := t
        have change (D : Mask α) (s : Sub D (win M p)) :
            M.r (pre p (i+1) D) = M.r (pre p i D) + if D x then 1 else 0 := by
          by_cases h : D x
          · simp only [h, ↓reduceIte]; exact mass M p i D s ex h
          simp only [h, ↓reduceIte, Nat.add_zero]; rw [stay p i D (fun z e => (p.inj (e.trans ex.symm)).symm ▸ h)]
        rw [change U su,change V sv,change W sw, mass M p i _ (fun _ a => a) ex hx]
        rw [← eq] at hx
        change U x ∨ V x at hx
        have : W x ↔ U x ∧ V x := Iff.rfl
        split <;> split <;> split <;> grind
      · have e (D : Mask α) (s : Sub D (win M p)) :=
          stay p i D (fun z hz h => t ⟨z,hz,s z h⟩)
        rw [e U su,e V sv,e W sw,e _ (fun _ a => a)]
        exact ih
  have endp (D : Mask α) : pre p p.size D = D := by funext b; simp [pre,p.bound]
  simpa only [endp] using step p.size

theorem prefRank (M : Rank α) (p : Order α) (i : Nat) :
    M.r (pre p i (win M p)) = M.r (fun z => p.pos z < i) := by
  induction i with
  | zero => congr 1; funext b; simp [pre]
  | succ i ih =>
    by_cases t : ∃ x, p.pos x = i
    · obtain ⟨x,eq⟩ := t
      have e : (fun z => p.pos z < i+1) = add x (fun z => p.pos z < i) := by
        funext b
        have : b = x ↔ p.pos b = i := ⟨fun g => g.symm ▸ eq,fun f => p.inj (f.trans eq.symm)⟩
        simp only [add]; grind
      rw [e]
      have := M.step x (fun z => p.pos z < i)
      by_cases h : win M p x
      · rw [mass M p i _ (fun _ a => a) eq h]
        unfold win at h
        rw [eq] at h
        omega
      rw [stay p i _ (fun b g => (p.inj (g.trans eq.symm)).symm ▸ h)]
      unfold win at h
      rw [eq] at h
      omega
    · rw [stay p i _ (fun b g _ => t ⟨b,g⟩)]
      rw [show (fun z => p.pos z < i+1) = (fun z => p.pos z < i) by
        funext z; have h : p.pos z ≠ i := fun a => t ⟨z,a⟩; apply propext; omega]
      exact ih

/-- Dependence in a second matroid persists along the winning subsequence. -/
theorem winnerGap (M R : Rank α) (p : Order α) (i : Nat)
    (h : M.r (pre p i (win R p)) < R.r (pre p i (win R p))) :
    M.r (win R p) < R.r (win R p) := by
  have more (d : Nat) :
      M.r (pre p (i+d) (win R p)) < R.r (pre p (i+d) (win R p)) := by
    induction d with
    | zero => exact h
    | succ d ih =>
      let j := i+d
      rw [← Nat.add_assoc]
      by_cases a : ∃ x, p.pos x = j ∧ win R p x
      · obtain ⟨x,e,w⟩ := a
        rw [mass R p j _ (fun _ u => u) e w, bump p j _ e w]
        have := M.step x (pre p j (win R p))
        subst j
        omega
      rw [stay p j _ (fun x e w => a ⟨x,e,w⟩)]
      exact ih
  have eq : pre p (i+p.size) (win R p) = win R p := by
    funext x
    have := p.bound x
    simp [pre,show p.pos x < i+p.size by omega]
  simpa only [eq] using more p.size

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

def fund (M : Rank α) (p : Order α) (z b : α) :=
  win M p b ∧ M.r (fun t => win M p t ∧ t ≠ b) <
    M.r (add z (fun t => win M p t ∧ t ≠ b))

private theorem spanFund (M : Rank α) (p : Order α) (z : α) :
    M.r (add z (fund M p z)) ≤ M.r (fund M p z) := by
  let G := win M p
  have all : M.r (add z G) ≤ M.r G := by
    have h := prefRank M p p.size
    rw [show pre p p.size (win M p) = G by funext b; simp [pre,p.bound,G]] at h
    rw [h]
    exact mono M xs full (fun b _ => p.bound b)
  let S (l : List α) : Mask α := fun b => G b ∧ (b ∉ l ∨ fund M p z b)
  have aux (l : List α) : M.r (add z (S l)) ≤ M.r (S l) := by
    induction l with
    | nil => simpa only [show S [] = G by funext b; simp [S]] using all
    | cons b l ih =>
      by_cases k : S l b ∧ ¬fund M p z b
      · let V : Mask α := fun t => G t ∧ t ≠ b
        have eq : join (S l) V = G := by
          funext t
          have := k.1
          simp only [join,V,S] at *
          grind
        have v : M.r (add z V) ≤ M.r V :=
          Nat.le_of_not_gt (fun a => k.2 ⟨k.1.1,a⟩)
        have w := modBasis M p (S l) V eq
        rw [show (fun t => S l t ∧ V t) = S (b::l) by
          funext t; simp only [S,V,List.mem_cons]; grind] at w
        have u := mono M xs full (A := win M p) (B := join (add z (S l)) (add z V))
          (by rw [← show join (S l) V = win M p from eq]; exact fun _ a => a.imp Or.inr Or.inr)
        -- Add z to the common part too, without increasing either side.
        have f := dr M xs full (A := add z (S (b::l))) (B := add z (S l))
          (by intro t ht; simp only [add,S,List.mem_cons] at *; grind) (add z V)
        rw [show join (add z (S (b::l))) (add z V) = add z V by
          funext t; simp only [join,S,add,V,List.mem_cons]; grind] at f
        omega
      rw [show S (b::l) = S l by funext t; simp only [S,List.mem_cons] at *; grind]
      exact ih
  simpa only [show S xs = fund M p z by
    funext t; simp [S,full,G,fund]] using aux xs

def canonical (xs : List α) (full : ∀ x, x ∈ xs) (M : Rank α) (p : Order α) : Supports M p where
  s := fund M p
  ins := fun _ _ h => h.1
  span := spanFund xs full M p
  modular := modBasis M p
  early := by
    intro z b hb
    apply Nat.le_of_not_gt
    intro h
    have a : Sub (pre p (p.pos z+1) (win M p)) (fun t => win M p t ∧ t ≠ b) :=
      fun t ht => ⟨ht.1,fun e => by have := ht.2; subst t; omega⟩
    have bad := Rank.smaller a hb.2
    have upper := mono M xs full
      (A := add z (pre p (p.pos z+1) (win M p))) (B := fun t => p.pos t < p.pos z+1)
      (by intro t ht; rcases ht with rfl|ht; exact Nat.lt_succ_self _; exact ht.2)
    have := prefRank M p (p.pos z+1)
    omega

private theorem splitRank (S : Supports M p) (U V A : Mask α)
    (uv : join U V = win M p) (ca : ∀ b, U b → V b → A b)
    (split : ∀ z, A z → M.r (add z U) ≤ M.r U ∨ M.r (add z V) ≤ M.r V) :
    M.r (join A U) + M.r (join A V) ≤ M.r A + M.r (win M p) := by
  let C : Mask α := fun b => U b ∧ V b
  have a := sumPick M U V C A (fun _ h => h.1) (fun _ h => h.2) split xs
  have t (X : Mask α) : M.r X + tally (pick M X A) xs = M.r (join A X) := by
    simpa only [show pool X A xs = join A X by funext b; simp [pool,seen,full,join,or_comm]]
      using total M X A xs
  have h := t C
  rw [show join A C = A by funext b; simp only [join,C]; grind] at h
  have eq : M.r U + M.r V = M.r C + M.r (win M p) := S.modular U V uv
  have := t U
  have := t V
  omega

/-- A rank drop over any mask respecting the support cut forces
the two labels onto the same side. -/
theorem supportedCell (S : Supports M p) (c A : Mask α) {x y : α}
    (side : ∀ z, A z ∨ z = y → ∀ b, S.s z b → A b ∨ (c b ↔ c z))
    (sx : (win M p x ∧ c x) ∨ (∀ b, S.s x b → A b ∨ c b)) (ax : M.r A < M.r (add x A))
    (no : ¬M.r (add y A) < M.r (add x (add y A))) : c y := by
  apply Classical.byContradiction
  intro cy
  let U : Mask α := fun b => win M p b ∧ (A b ∨ c b)
  let V : Mask α := fun b => win M p b ∧ (A b ∨ ¬c b)
  have uv : join U V = win M p := by funext b; simp only [join,U,V]; grind
  have vr (z : α) (hz : A z ∨ z = y) (cz : ¬c z) : M.r (add z V) ≤ M.r V := by
    apply Nat.le_of_not_gt
    intro inc
    apply Nat.not_lt_of_ge (S.span z)
    refine Rank.smaller ?_ inc
    exact fun b hb => ⟨S.ins z b hb,(side z hz b hb).imp_right fun h a => cz (h.mp a)⟩
  have split (z : α) (hz : A z) : M.r (add z U) ≤ M.r U ∨ M.r (add z V) ≤ M.r V := by
    by_cases cz : c z
    · left
      apply Nat.le_of_not_gt
      intro inc
      apply Nat.not_lt_of_ge (S.span z)
      refine Rank.smaller ?_ inc
      exact fun b hb => ⟨S.ins z b hb,(side z (.inl hz) b hb).imp_right fun h => h.mpr cz⟩
    exact Or.inr (vr z (.inl hz) cz)
  have cut := splitRank xs full S U V A uv (by simp only [U,V]; grind) split
  have ux : M.r (add x U) ≤ M.r U := by
    rcases sx with h|sx
    · have u : U x := ⟨h.1,Or.inr h.2⟩
      rw [show add x U = U by funext i; unfold add; grind]
      exact Nat.le_refl _
    apply Nat.le_of_not_gt
    intro inc
    exact Nat.not_lt_of_ge (S.span x) (Rank.smaller
      (fun b h => ⟨S.ins x b h,sx b h⟩) inc)
  have xu := M.diminish x U (join A U) (fun _ => Or.inr)
  have uax := mono M xs full (A := add x A) (B := add x (join A U))
    (fun _ h => h.imp_right Or.inl)
  have drop := dr M xs full (show Sub (add x A) (add x (join A U)) from
    fun _ h => h.imp_right Or.inl) V
  have big := mono M xs full (A := win M p) (B := join (add x (join A U)) V) (by
    rw [← uv]; intro b h; exact h.imp_left (fun g => Or.inr (Or.inr g)))
  have inc : M.r (join A V) < M.r (add x (join A V)) := by
    rw [show join (add x A) V = add x (join A V) by funext b; simp [add,join,or_assoc]] at drop
    omega
  have vy := M.diminish y V (join A V) (fun _ => Or.inr)
  have := vr y (.inr rfl) cy
  have grow := mono M xs full (A := add x (join A V)) (B := add x (add y (join A V)))
    (fun _ h => h.imp_right Or.inr)
  apply no
  exact Rank.smaller (B := add y (join A V)) (fun _ h => h.imp_right Or.inl) (by omega)

theorem parallelCell (S : Supports M p) (c A : Mask α) {x y : α}
    (side : ∀ z, A z ∨ z = y → ∀ b, S.s z b → A b ∨ (c b ↔ c z))
    (wx : win M p x) (ax : M.r A < M.r (add x A))
    (no : ¬M.r (add y A) < M.r (add x (add y A))) (cx : c x) : c y :=
  supportedCell xs full S c A side (.inl ⟨wx,cx⟩) ax no

theorem dotCell (S : Supports M p) (c : Mask α) (hc : Respects S q c)
    {x y : α} (d : dot M p q x y) (cx : c x) : c y := by
  let A := rect p q x (q.pos y)
  have side (z : α) (hz : A z ∨ z = y) (b : α) (hb : S.s z b) :
      A b ∨ (c b ↔ c z) := by
    by_cases h : A b
    · exact Or.inl h
    right
    have e := S.early z b hb
    by_cases eq : z = b
    · subst z; rfl
    have ne : q.pos z ≠ q.pos b := fun f => eq (q.inj f)
    apply hc z b hb
    simp only [A,rect] at h hz
    rcases hz with h'|rfl <;> omega
  have no := d.2
  unfold live at no
  rw [nextRect] at no
  exact parallelCell xs full S c A side (source d) d.1 no cx

theorem pathCell (S : Supports M p) (c : Mask α) (hc : Respects S q c)
    {x y : α} (h : Path M p q x y) (cx : c x) : c y := by
  induction h with
  | done => assumption
  | step d _ _ ih => exact ih (dotCell xs full S c hc d cx)

theorem both (S : Supports M p) (T : Supports M q) (c e : Mask α)
    (hc : Respects S q c) (he : Respects T p e)
    {x y : α} (h : paired M p q x y) (cx : c x) (ey : e y) : c y ∧ e x :=
  ⟨pathCell xs full S c hc h.2.2 cx, pathCell xs full T e he (reversePair h).2.2 ey⟩

/-- Undirected paths of fundamental exchanges reversed by q. -/
inductive Walk (M : Rank α) (p q : Order α) (x : α) : α → Prop
  | start : Walk M p q x x
  | fwd {b z} : Walk M p q x b → fund M p z b → q.pos z < q.pos b → Walk M p q x z
  | rev {b z} : Walk M p q x z → fund M p z b → q.pos z < q.pos b → Walk M p q x b

theorem walks {x y : α} (h : paired M p q x y) :
    Walk M p q x y ∧ Walk M q p y x := by
  apply both xs full (canonical xs full M p) (canonical xs full M q)
    (Walk M p q x) (Walk M q p y) _ _ h .start .start
  all_goals exact fun _ _ a lt =>
    ⟨fun w => .fwd w a lt,fun w => .rev w a lt⟩

theorem matchWalks {x : α} (w : win M p x) (l : ¬win M q x) :
    ∃ y, paired M p q x y ∧ Walk M p q x y ∧ Walk M q p y x ∧
      p.pos x < p.pos y ∧ q.pos y < q.pos x ∧
      (∀ z, paired M p q x z → y = z) ∧ (∀ z, paired M p q z y → x = z) := by
  obtain ⟨y,h,u⟩ := matching w l
  have a := walks xs full h
  have b := inversion h
  exact ⟨y,h,a.1,a.2,b.1,b.2,u,fun z hz =>
    endpoint (reversePair h).2.2 (reversePair hz).2.2 h.1.2 hz.1.2⟩

end LinearMatroid.DotCells
