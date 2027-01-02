import LinearMatroid.HallForest

/-! Two distinct forced partners via a prefix restricted to one ideal. -/
namespace LinearMatroid.HallPair
open InversionMatch DirectExchange ExchangeCover SwapComponents HallDelay
variable {α : Type} {M : Rank α} {p q : Order α} {R A : α → α → Prop}
  {a b x : α} {L U J K : Mask α}

def join (L U : Mask α) : Mask α := fun i => L i ∨ U i

def hit (M : Rank α) (R A : α → α → Prop) (p : Order α) (b x : α) :=
  win M p x ∧ edge M R b x ∧ A b x ∧ p.pos x < p.pos b

theorem pick (hp : respects R p) (ik : ideal R K) (av : avail R K b)
    (j : Nat) (le : j ≤ p.pos b)
    (forced : ∀ v, p.pos v < j → ¬ K v → A b v)
    (live : raises M b K) (dead : ¬ raises M b (scan K p j)) :
    ∃ x, hit M R A p b x ∧ raises M x (scan K p (p.pos x)) ∧
      ¬ raises M x (add b (scan K p (p.pos x))) := by
  obtain ⟨z,lt,w,d⟩ := blocker live j dead
  let D := scan K p (p.pos z)
  have fresh : ¬ D z := by
    intro h
    have eq : add z D = D := by funext i; unfold add; grind
    exact d (eq.symm ▸ (show raises M b D from w))
  have comm : add z (add b D) = add b (add z D) := by funext i; unfold add; grind
  change M.r D < M.r (add b D) at w
  change ¬ M.r (add z D) < M.r (add b (add z D)) at d
  have step := M.step z (add b D)
  rw [comm] at step
  have := M.step z D
  have wz : M.r D < M.r (add z D) := by omega
  have zb : p.pos z < p.pos b := by omega
  refine ⟨z,⟨Rank.smaller (fun _ h => Or.inr h) wz,?_,
    forced _ lt (fun h => fresh (Or.inl h)),zb⟩,wz,?_⟩
  · refine ⟨fun h => Nat.lt_irrefl _ (h ▸ zb),D,?_,⟨?_,?_⟩,⟨fresh,?_⟩,?_⟩
    · exact fun i k e h => h.imp (ik i k e) (Nat.lt_trans (hp i k e))
    · exact fun h => h.elim av.1 (Nat.lt_asymm zb)
    · exact fun i h => Or.inl (av.2 i h)
    · exact fun i h => Or.inr (hp i z h)
    · omega
  · change ¬ M.r (add b D) < M.r (add z (add b D))
    rw [comm]; omega

/-- The second scan starts with all of the first seed plus b. -/
theorem pairFrom (hp : respects R p) (ik : ideal R K) (iu : ideal R U)
    (ak : avail R K b) (au : avail R (join K U) a) (bu : U b)
    (j : Nat) (le : j ≤ p.pos b)
    (fb : ∀ v, p.pos v < j → ¬ K v → A b v)
    (fa : ∀ v, p.pos v < p.pos a → ¬ U v → A a v)
    (live : raises M b K) (dead : ¬ raises M b (scan K p j))
    (other : raises M a (join K U)) (lose : ¬ win M p a) :
    ∃ y z, hit M R A p a y ∧ hit M R A p b z ∧ y ≠ z := by
  obtain ⟨z,bz,_,nz⟩ := pick hp ik ak j le fb live dead
  have ij : ideal R (join K U) := fun i k e h => h.imp (ik i k e) (iu i k e)
  obtain ⟨y,ay,wy,_⟩ := pick hp ij au (p.pos a) (Nat.le_refl _)
    (fun v h n => fa v h (fun e => n (Or.inr e))) other
    (fun w => lose (Rank.smaller (fun _ h => Or.inr h) w))
  refine ⟨y,z,ay,bz,?_⟩
  rintro rfl
  apply nz
  refine Rank.smaller ?_ wy
  rintro i (rfl|e)
  · exact Or.inl (Or.inr bu)
  · exact e.imp_left Or.inl

/-- Outside a target's weak upset. -/
def pre (A : α → α → Prop) (a : α) : Mask α := fun i => i ≠ a ∧ ¬ A a i

def both (A : α → α → Prop) (a b : α) : Mask α :=
  fun i => pre A a i ∧ pre A b i

theorem down (tr : ∀ i j k, A i j → A j k → A i k) (a : α) : ideal A (pre A a) := by
  intro i k e h
  exact ⟨fun s => h.2 (s ▸ e),fun g => h.2 (tr _ _ _ g e)⟩

open Classical in
theorem front (hq : respects A q) (d : ideal A L) :
    ∃ r : Order α, respects A r ∧ (∀ i, L i ↔ r.pos i < q.size) ∧
      ∀ i j, ¬ L j → q.pos i < q.pos j → r.pos i < r.pos j := by
  let f := fun i => if L i then 0 else 1
  let r := ExchangeSaturation.refineOrder q f 2 (by intro i; unfold f; split <;> decide)
  refine ⟨r,?_,?_,?_⟩
  · intro i j h
    have le : f i ≤ f j := by
      have := d i j h
      unfold f; split <;> split <;> grind
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q.size le) (hq _ _ h)
  · intro i
    change L i ↔ f i * q.size + q.pos i < q.size
    have := q.bound i
    by_cases h : L i <;> simp [f,h] <;> omega
  · intro i j n lt
    have le : f i ≤ f j := by simp [f,n]; split <;> decide
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q.size le) lt


theorem extend (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (du : ideal A U) (dl : ideal A L) (al : L a)
    (kl : Sub K L) (inter : ∀ i, U i → L i → K i) (w : raises M a K) :
    raises M a (join K U) := by
  obtain ⟨r,hr,pr,_⟩ := front hq du
  obtain ⟨s,hs,ps,st⟩ := front hr dl
  refine HallForest.lift (q := r) (r := s) q.size w
    (fun i h => h.imp_right (pr i).mp) (fixed r s hr hs) ?_
  intro i lt n
  have nl : ¬ L i := fun li => n (inter i ((pr i).mpr lt) li)
  have hi := mt (ps i).mpr nl
  rintro v (rfl|h|h)
  · exact Nat.lt_of_lt_of_le ((ps _).mp al) (Nat.le_of_not_gt hi)
  · exact Nat.lt_of_lt_of_le ((ps _).mp (kl v h)) (Nat.le_of_not_gt hi)
  · exact st _ _ nl h

theorem late (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (tr : ∀ i j k, A i j → A j k → A i k) (w : win M q a) :
    raises M a (pre A a) := by
  obtain ⟨r,hr,pr,_⟩ := front hq (down tr a)
  have hi := mt (pr a).mpr (fun h => h.1 rfl)
  exact Rank.smaller (fun i h => Nat.lt_of_lt_of_le ((pr i).mp h)
    (Nat.le_of_not_gt hi)) (fixed q r hq hr a w)

theorem between (hp : respects R p) (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, R i j → A i j)
    (ab : pre A b a) (ba : pre A a b)
    (wb : win M q b) (na : ¬ win M p a)
    (j : Nat) (le : j ≤ p.pos b)
    (d : ¬ raises M b (scan (both A a b) p j))
    (live : raises M a (fun i => both A a b i ∨ (pre A b i ∧ p.pos i < j))) :
    ∃ y z, hit M R A p a y ∧ hit M R A p b z ∧ y ≠ z := by
  let K := fun i => both A a b i ∨ (pre A b i ∧ p.pos i < j)
  have kl : Sub K (pre A b) := fun i h => h.elim And.right And.left
  have da : ideal R (pre A a) := fun i k h => down tr a i k (sub _ _ h)
  have db : ideal R (pre A b) := fun i k h => down tr b i k (sub _ _ h)
  have ik : ideal R K := by
    rintro i k e (⟨u,v⟩|⟨v,lt⟩)
    · exact Or.inl ⟨da i k e u,db i k e v⟩
    · exact Or.inr ⟨db i k e v,Nat.lt_trans (hp i k e) lt⟩
  have nka : ¬ K a := by
    intro h
    have eq : add a K = K := by funext i; unfold add; grind
    change M.r K < M.r (add a K) at live
    rw [eq] at live; omega
  have avb : avail R K b := by
    refine ⟨fun e => (kl _ e).1 rfl,?_⟩
    intro i h
    have l := hp i b h
    have n : pre A b i := ⟨fun e => Nat.lt_irrefl _ (e ▸ l),
      fun e => Nat.lt_asymm (hq i b (sub i b h)) (hq b i e)⟩
    exact Or.inl ⟨da i b h ba,n⟩
  have ava : avail R (join K (pre A a)) a := by
    refine ⟨fun h => h.elim nka (fun e => e.1 rfl),?_⟩
    intro i h
    have l := hp i a h
    exact Or.inr ⟨fun e => Nat.lt_irrefl _ (e ▸ l),
      fun e => Nat.lt_asymm (hq i a (sub i a h)) (hq a i e)⟩
  refine pairFrom hp ik da avb ava ba j le ?_ ?_
    (Rank.smaller kl (late hq fixed tr wb)) ?_ ?_ na
  · intro v lt n
    apply Classical.byContradiction
    intro e
    exact n (Or.inr ⟨⟨fun h => Nat.lt_irrefl _ (h ▸ Nat.lt_of_lt_of_le lt le),e⟩,lt⟩)
  · intro v lt n
    exact Classical.byContradiction fun e => n ⟨fun h => Nat.lt_irrefl _ (h ▸ lt),e⟩
  · exact fun h => d (Rank.smaller (fun _ k => k.imp_left Or.inl) h)
  · exact extend hq fixed (down tr a) (down tr b) ab kl
      (fun i u v => Or.inl ⟨u,v⟩) live


theorem drop (p : Order α) (live : raises M a J) (loss : ¬ win M p a) :
    ∃ x, p.pos x < p.pos a ∧ raises M a (scan J p (p.pos x)) ∧
      ¬ raises M a (scan J p (p.pos x+1)) ∧ ¬ J x := by
  have d : ¬ raises M a (scan J p (p.pos a)) :=
    fun h => loss (Rank.smaller (fun _ e => Or.inr e) h)
  obtain ⟨x,l,w,k⟩ := blocker live _ d
  refine ⟨x,l,w,by rwa [DirectExchange.step],?_⟩
  intro h
  let D := scan J p (p.pos x)
  have mem : D x := Or.inl h
  have eq : add x D = D := by funext i; unfold add; grind
  exact k (eq.symm ▸ (show raises M a D from w))

theorem shorter {z : α} (w : raises M a (scan J p (p.pos z)))
    (h : p.pos x < p.pos z ∨ (x = z ∧ ¬ L x)) :
    raises M a (fun i => J i ∨ (L i ∧ p.pos i < p.pos x + 1)) := by
  refine Rank.smaller ?_ w
  rintro i (u|⟨li,lt⟩)
  · exact Or.inl u
  right
  rcases h with h|⟨rfl,n⟩
  · omega
  · have ne : p.pos i ≠ p.pos x := fun e => n (p.inj e ▸ li)
    omega

/-- Any two incomparable missed winners have distinct partners. -/
theorem pair (hp : respects R p) (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, R i j → A i j)
    (ab : pre A b a) (ba : pre A a b)
    (wa : win M q a) (wb : win M q b)
    (na : ¬ win M p a) (nb : ¬ win M p b) :
    ∃ y z, hit M R A p a y ∧ hit M R A p b z ∧ y ≠ z := by
  let J := both A a b
  have eq : both A b a = J := by funext i; exact propext and_comm
  have la : raises M a J := Rank.smaller (fun _ h => h.1) (late hq fixed tr wa)
  have lb : raises M b J := Rank.smaller (fun _ h => h.2) (late hq fixed tr wb)
  obtain ⟨x,lx,wx,dx,nx⟩ := drop p la na
  obtain ⟨z,lz,wz,dz,_⟩ := drop p lb nb
  by_cases h : p.pos z < p.pos x ∨ (z = x ∧ ¬ pre A b z)
  · exact between hp hq fixed tr sub ab ba wb na (p.pos z+1) lz dz (shorter wx h)
  have g : p.pos x < p.pos z ∨ (x = z ∧ ¬ pre A a x) := by
    by_cases e : p.pos x = p.pos z
    · have u := p.inj e
      subst z
      exact Or.inr ⟨rfl,fun ha => h (Or.inr ⟨rfl,fun hb => nx ⟨ha,hb⟩⟩)⟩
    · have := mt Or.inl h
      omega
  obtain ⟨i,k,bi,ak,ne⟩ := between hp hq fixed tr sub ba ab wa nb (p.pos x+1) lx
    (by rw [eq]; exact dx) (by rw [eq]; exact shorter wz g)
  exact ⟨k,i,ak,bi,Ne.symm ne⟩


theorem comparable (hp : respects R p) (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, R i j → A i j) (ba : A b a)
    (wa : win M q a) (wb : win M q b)
    (na : ¬ win M p a) (nb : ¬ win M p b) :
    ∃ y z, hit M R A p a y ∧ hit M R A p b z ∧ y ≠ z := by
  have d (u : α) : ideal R (pre A u) := fun i k h => down tr u i k (sub i k h)
  have av (u : α) : avail R (pre A u) u := by
    refine ⟨fun h => h.1 rfl,?_⟩
    intro i h
    have l := hp i u h
    exact ⟨fun e => Nat.lt_irrefl _ (e ▸ l),
      fun e => Nat.lt_asymm (hq i u (sub i u h)) (hq u i e)⟩
  have forced (u v : α) (lt : p.pos v < p.pos u) (n : ¬ pre A u v) : A u v :=
    Classical.byContradiction fun g => n ⟨fun h => Nat.lt_irrefl _ (h ▸ lt),g⟩
  have lt := hq b a ba
  have ha : pre A a b := ⟨fun h => Nat.lt_irrefl _ (h ▸ lt),
    fun e => Nat.lt_asymm lt (hq a b e)⟩
  have eq : join (pre A b) (pre A a) = pre A a := by
    funext i
    apply propext
    exact ⟨fun h => h.elim (fun g => ⟨fun e => g.2 (e.symm ▸ ba),
      fun f => g.2 (tr b a i ba f)⟩) id, Or.inr⟩
  exact pairFrom hp (d b) (d a) (av b) (eq.symm ▸ av a) ha (p.pos b) (Nat.le_refl _)
    (forced b) (forced a) (late hq fixed tr wb)
    (fun h => nb (Rank.smaller (fun _ k => Or.inr k) h))
    (eq.symm ▸ late hq fixed tr wa) na

/-- Every two distinct missed winners admit an injective assignment,
with no rank restriction or restriction on the public comparisons. -/
theorem twoTargets (hp : respects R p) (hq : respects A q)
    (fixed : ∀ r s, respects A r → respects A s → ∀ i, win M r i → win M s i)
    (tr : ∀ i j k, A i j → A j k → A i k)
    (sub : ∀ i j, R i j → A i j) (ne : a ≠ b)
    (wa : win M q a) (wb : win M q b)
    (na : ¬ win M p a) (nb : ¬ win M p b) :
    ∃ y z, hit M R A p a y ∧ hit M R A p b z ∧ y ≠ z := by
  by_cases ba : A b a
  · exact comparable hp hq fixed tr sub ba wa wb na nb
  by_cases ab : A a b
  · obtain ⟨i,k,bi,ak,n⟩ := comparable hp hq fixed tr sub ab wb wa nb na
    exact ⟨k,i,ak,bi,n.symm⟩
  exact pair hp hq fixed tr sub ⟨ne,ba⟩ ⟨ne.symm,ab⟩ wa wb na nb

end LinearMatroid.HallPair
