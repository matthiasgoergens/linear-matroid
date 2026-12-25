import LinearMatroid.ExchangeCuts
namespace LinearMatroid.HomeQuota
open Runnable Runnable.ExchangeCuts

/-- For a cut c, charge the public quota on earlier homes
and one for every selected label on later homes. -/
def fee (h : Nat → Nat) (E B A : List Nat) (c : Nat) :=
  (E.filter (fun x => if h x < c then B.contains x else A.contains x)).length

def rank (h : Nat → Nat) (E B A : List Nat) :=
  ((List.range (E.map h).sum.succ.succ).map (fee h E B A)).foldl min E.length

variable (h : Nat → Nat) (E B : List Nat)

theorem min_spec (f : Nat → Nat) (L : List Nat) (v : Nat) :
    ((L.map f).foldl min v ≤ v ∧ ∀ c ∈ L, (L.map f).foldl min v ≤ f c) ∧
    ((L.map f).foldl min v = v ∨ ∃ c ∈ L, (L.map f).foldl min v = f c) := by
  induction L generalizing v with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨le,all⟩,eq⟩ := ih (min v (f x))
    simp only [List.map_cons,List.foldl_cons,List.forall_mem_cons]
    refine ⟨⟨by omega,by omega,all⟩,?_⟩
    rcases eq with g|⟨c,m,g⟩
    · by_cases t : v ≤ f x
      · exact Or.inl (by omega)
      · exact Or.inr ⟨x,by simp,by omega⟩
    · exact Or.inr ⟨c,by simp [m],g⟩

abbrev top := (E.map h).sum + 1

theorem upper (A : List Nat) (c : Nat) (le : c ≤ top h E) :
    rank h E B A ≤ fee h E B A c :=
  (min_spec _ _ _).1.2 c (List.mem_range.mpr (Nat.lt_succ_of_le le))

theorem witness (A : List Nat) :
    ∃ c ≤ top h E, rank h E B A = fee h E B A c := by
  rcases (min_spec (fee h E B A) (List.range (top h E + 1)) E.length).2 with eq|⟨c,m,eq⟩
  · have u := upper h E B A 0 (Nat.zero_le _)
    have t : fee h E B A 0 ≤ E.length := List.length_filter_le _ _
    change rank h E B A = E.length at eq
    exact ⟨0,Nat.zero_le _,by omega⟩
  · exact ⟨c,Nat.le_of_lt_succ (List.mem_range.mp m),eq⟩

theorem insert_fee (nd : E.Nodup) (A : List Nat) (x c : Nat) :
    fee h E B (x :: A) c = fee h E B A c +
      if x ∈ E ∧ x ∉ A ∧ c ≤ h x then 1 else 0 := by
  induction E with
  | nil => simp [fee]
  | cons y ys ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    specialize ih nd
    simp only [fee, List.filter_cons, List.mem_cons] at *
    by_cases e : x = y
    · subst y
      simp [out] at ih
      by_cases a : x ∈ A <;> by_cases b : h x < c <;>
        simp [a,b,Nat.not_le.mpr, show (c ≤ h x) = (¬h x < c) by simp] at * <;> grind
    · simp [e,Ne.symm e] at *
      split <;> simp_all <;> split <;> simp_all <;> omega

theorem cross (A D : List Nat) (s : A ⊆ D) {p q : Nat} (le : p ≤ q) :
    fee h E B A p + fee h E B D q ≤ fee h E B A q + fee h E B D p := by
  induction E with
  | nil => simp [fee]
  | cons x xs ih =>
    have inc : x ∈ A → x ∈ D := fun m => s m
    simp only [fee,List.filter_cons] at *
    simp only [apply_ite List.length,List.length_cons] at *
    grind

theorem congr_fee (A D : List Nat) (eq : ∀ x, x ∈ A ↔ x ∈ D) (c : Nat) :
    fee h E B A c = fee h E B D c := by
  simp [fee,eq]

theorem lawful (nd : E.Nodup) : Lawful (rank h E B) where
  ext A D eq := by
    unfold rank
    rw [funext (congr_fee h E B A D eq)]
  step x A := by
    obtain ⟨i,hi,ei⟩ := witness h E B (x::A)
    obtain ⟨j,hj,ej⟩ := witness h E B A
    have u := upper h E B A i hi
    have v := upper h E B (x::A) j hj
    rw [insert_fee h E B nd] at ei v
    split at ei <;> split at v <;> omega
  diminish x A D sub := by
    obtain ⟨i,hi,ei⟩ := witness h E B (x::A)
    obtain ⟨j,hj,ej⟩ := witness h E B D
    rcases Nat.le_total j i with le|le
    · have u := upper h E B A j hj
      have v := upper h E B (x::D) i hi
      have c := cross h E B A D sub le
      rw [insert_fee h E B nd] at ei v
      have := fun m : x ∈ A => sub x m
      grind
    · have u := upper h E B A i hi
      have v := upper h E B (x::D) j hj
      rw [insert_fee h E B nd] at ei v
      have := fun m : x ∈ A => sub x m
      grind

theorem home_lt (x : Nat) (m : x ∈ E) : h x < top h E := by
  induction E with
  | nil => contradiction
  | cons a E ih =>
    simp only [top,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp m with rfl | k
    · omega
    · specialize ih k; omega

theorem full_fee (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E) (c : Nat) :
    fee h E B B c = B.length := by
  have eq : (E.filter B.contains).length = B.length := by
    have s : E.filter B.contains ⊆ B := by intro z; simp
    have t : B ⊆ E.filter B.contains := by intro z; simp; grind
    exact Nat.le_antisymm (List.Nodup.length_le_of_subset (nd.filter _) s)
      (nb.length_le_of_subset t)
  unfold fee
  simpa only [ite_self] using eq

theorem basis (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E) :
    Basis (rank h E B) [] E B := by
  have zero := upper h E B [] 0 (Nat.zero_le _)
  have z : fee h E B [] 0 = 0 := by simp [fee]
  obtain ⟨i,_,eq⟩ := witness h E B B
  rw [full_fee h E B nd nb sub] at eq
  have lo := ExchangeCuts.mono (lawful h E B nd) sub
  have hi := upper h E B E (top h E) (Nat.le_refl _)
  have same : fee h E B E (top h E) = fee h E B B (top h E) := by
    unfold fee
    exact congrArg List.length (List.filter_congr (by intro x hx; simp [home_lt h E x hx]))
  rw [same,full_fee h E B nd nb sub] at hi
  refine ⟨sub,nb,?_,?_⟩ <;> simp only [List.append_nil] <;> omega

/-- Every prefix is tight. Moving a winner to a later home is
allowed, while the opposite move overloads an intermediate cut. -/
theorem exchange (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E) (x y : Nat) :
    Exchange (rank h E B) [] E B x y ↔
      x ∈ B ∧ y ∈ E ∧ y ∉ B ∧ h x ≤ h y := by
  simp only [Exchange,List.append_nil]
  refine and_congr_right fun xb => and_congr_right fun ye => and_congr_right fun yn => ?_
  let D := B.filter (· != x)
  have diff (c : Nat) :
      fee h E B (y :: D) c + (if c ≤ h x then 1 else 0) =
        fee h E B B c + (if c ≤ h y then 1 else 0) := by
    have same := congr_fee h E B (x::D) B (by intro z; simp [D]; grind) c
    rw [insert_fee h E B nd] at same ⊢
    have xe := sub xb
    have nx : x ∉ D := by simp [D]
    have ny : y ∉ D := by simp [D,yn]
    simp only [xe,nx,ny,ye,not_false_eq_true,true_and] at same ⊢
    omega
  obtain ⟨i,_,eq⟩ := witness h E B B
  rw [full_fee h E B nd nb sub] at eq
  constructor
  · intro he
    have le := upper h E B (y::D) (h x) (Nat.le_of_lt (home_lt h E x (sub xb)))
    have z := diff (h x)
    rw [full_fee h E B nd nb sub] at z
    change rank h E B (y::D) = _ at he
    split at z <;> split at z <;> omega
  · intro he
    obtain ⟨j,_,ej⟩ := witness h E B (y::D)
    have lo := diff j
    rw [full_fee h E B nd nb sub] at lo
    have hi := upper h E B (y::D) 0 (Nat.zero_le _)
    have topEq := diff 0
    rw [full_fee h E B nd nb sub] at topEq
    change rank h E B (y::D) = _
    simp only [Nat.zero_le,↓reduceIte] at topEq
    split at lo <;> split at lo <;> omega

/-- If all home-compatible winners precede the losers, every
weight-prefix cut is tight at B. -/
theorem prefix_tight (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E)
    (w : Nat → Nat)
    (order : ∀ x ∈ B, ∀ y ∈ E, y ∉ B → h x ≤ h y → w x < w y) (t : Nat) :
    rank h E B (E.filter (fun z => decide (w z < t))) =
      (B.filter (fun z => decide (w z < t))).length := by
  have z := upper h E B [] 0 (Nat.zero_le _)
  have zero : fee h E B [] 0 = 0 := by simp [fee]
  have eq := (ExchangeCuts.tight (lawful h E B nd) (basis h E B nd nb sub)
    (fun z => decide (w z < t))).mpr (by
      intro x y e
      obtain ⟨xb,ye,yn,le⟩ := (exchange h E B nd nb sub x y).mp e
      have := order x xb y ye yn le
      simp; omega)
  rw [List.append_nil] at eq
  omega

theorem wins_on (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E)
    (w : Nat → Nat) (inj : ∀ x y, x ∈ E → y ∈ E → w x = w y → x = y)
    (order : ∀ x ∈ B, ∀ y ∈ E, y ∉ B → h x ≤ h y → w x < w y)
    (x : Nat) (xe : x ∈ E) : Wins (rank h E B) w [] E x ↔ x ∈ B := by
  let p := fun z => decide (w z < w x)
  let q := fun z => decide (w z < w x + 1)
  have mem (L : List Nat) (ls : L ⊆ E) (y : Nat) :
      y ∈ L.filter q ↔ (y = x ∧ x ∈ L) ∨ y ∈ L.filter p := by
    simp [p,q]
    by_cases eq : w y = w x
    · have : y ∈ L → y = x := fun yl => inj y x (ls yl) xe eq
      grind
    · grind
  have eq := (lawful h E B nd).ext (x :: E.filter p) (E.filter q) (by
    intro y
    rw [mem E (fun _ h => h),List.mem_cons]; simp [xe])
  have left : rank h E B (E.filter p) = (B.filter p).length :=
    prefix_tight h E B nd nb sub w order _
  have right : rank h E B (E.filter q) = (B.filter q).length :=
    prefix_tight h E B nd nb sub w order _
  unfold Wins gain below
  rw [List.append_nil,decide_eq_true_eq,eq,left,right]
  by_cases xb : x ∈ B
  · have loose : x ∉ B.filter p := by simp [p]
    have n : (x :: B.filter p).Nodup := List.nodup_cons.mpr ⟨loose,nb.filter _⟩
    have s : x :: B.filter p ⊆ B.filter q := by intro y; rw [mem B sub,List.mem_cons];simp [xb]
    have l := n.length_le_of_subset s
    rw [List.length_cons] at l
    exact iff_of_true l xb
  · have s : B.filter q ⊆ B.filter p := by intro y; rw [mem B sub]; simp [xb]
    have l := List.Nodup.length_le_of_subset (nb.filter q) s
    exact iff_of_false (Nat.not_lt.mpr l) xb

theorem wins (nd : E.Nodup) (nb : B.Nodup) (sub : B ⊆ E)
    (w : Nat → Nat) (inj : ∀ x y, w x = w y → x = y)
    (order : ∀ x ∈ B, ∀ y ∈ E, y ∉ B → h x ≤ h y → w x < w y)
    (x : Nat) (xe : x ∈ E) : Wins (rank h E B) w [] E x ↔ x ∈ B :=
  wins_on h E B nd nb sub w (fun x y _ _ => inj x y) order x xe

/-- Abstract cut rule valid also in any induced exchange graph.
Every intact home supplies both a resident winner and a resident
loser. The chosen representatives force agreement across homes. -/
theorem together (live win : Nat → Prop) (p : Nat → Bool)
    (same : ∀ x y, live x → live y → win x → ¬ win y → h x ≤ h y → p x = p y)
    (intact : Nat → Prop)
    (res : ∀ i, intact i → (∃ x, live x ∧ win x ∧ h x = i) ∧
      ∃ y, live y ∧ ¬ win y ∧ h y = i)
    (x y : Nat) (lx : live x) (ly : live y) (ix : intact (h x)) (iy : intact (h y)) :
    p x = p y := by
  have rep (z : Nat) (lz : live z) (iz : intact (h z)) :
      ∃ a b, live a ∧ win a ∧ live b ∧ ¬ win b ∧ h a = h z ∧ h b = h z ∧
        p a = p z ∧ p b = p z := by
    obtain ⟨⟨a,la,wa,ha⟩,⟨b,lb,wb,hb⟩⟩ := res _ iz
    have eq := same a b la lb wa wb (by omega)
    refine ⟨a,b,la,wa,lb,wb,ha,hb,?_⟩
    by_cases wz : win z
    · have := same z b lz lb wz wb (by omega)
      grind
    · have := same a z la lz wa wz (by omega)
      grind
  obtain ⟨a,b,la,wa,lb,wb,ha,hb,pa,pb⟩ := rep x lx ix
  obtain ⟨u,v,lu,wu,lv,wv,hu,hv,pu,pv⟩ := rep y ly iy
  rcases Nat.le_total (h x) (h y) with l|l
  · exact pa.symm.trans ((same a v la lv wa wv (by omega)).trans pv)
  · exact pb.symm.trans ((same u b lu lb wu wb (by omega)).symm.trans pu)

end LinearMatroid.HomeQuota
