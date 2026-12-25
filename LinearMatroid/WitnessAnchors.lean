import LinearMatroid.BatchDistance

/-! One fixed chain per endpoint controls truncated independent advances. -/
namespace LinearMatroid.WitnessAnchors
open ChainRange RangeUnion AnchorRounds BatchDistance Classical
noncomputable section
variable {α : Type} {p : Rel α} {g c : α → Nat} {k n : Nat} {xs : List α}

def risk (p : Rel α) (k : Nat) (g : α → Nat) (S : Mask α) (y : α) :=
  ∃ t, BatchDistance.Chain p (fun x => t ≤ g x) (k+1) y ∧
    ∀ x, (x = y ∨ p x y) → t ≤ g x → ¬S x

private theorem latest (P : Nat → Prop) (n : Nat) (h : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,l,r⟩ := h
    exact ⟨i,l,r,by intros; omega⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨_,Nat.le_refl _,e,fun _ l _ => l⟩
    obtain ⟨j,l,r⟩ := h
    obtain ⟨i,u,v,w⟩ := ih ⟨j,by grind,r⟩
    exact ⟨i,by omega,v,fun z a b => w z (by grind) b⟩

private theorem extract (s : Strict p) (og : ordered p g) {t m : Nat} {y : α}
    (h : BatchDistance.Chain p (fun x => t ≤ g x) m y) :
    ∃ l : List α, l.Nodup ∧ l.length = m ∧
      ∀ x ∈ l, (x = y ∨ p x y) ∧ t ≤ g x := by
  induction h with
  | @one x a => exact ⟨[x],by simp,by simp,by simp [a]⟩
  | @next i x z _ r u ih =>
    obtain ⟨l,nd,len,h⟩ := ih
    have old (y : α) (a : y ∈ l) : p y z := by
      rcases (h y a).1 with e|v
      · exact e.symm ▸ r
      · exact s.tr v r
    have ne : z ∉ l := fun a => Nat.lt_irrefl _ (og _ _ (old z a))
    refine ⟨z::l,List.nodup_cons.mpr ⟨ne,nd⟩,by simp [len],?_⟩
    intro y a
    rcases List.mem_cons.mp a with e|b
    · subst y; exact ⟨.inl rfl,u⟩
    · exact ⟨.inr (old y b),(h y b).2⟩

/-- The list is chosen outside the quantifier over samples. -/
theorem fixedList (s : Strict p) (og : ordered p g) (k : Nat) (y : α) :
    (∀ S, ¬risk p k g S y) ∨
    ∃ l : List α, l.Nodup ∧ l.length = k+1 ∧
      ∀ S, risk p k g S y → ∀ x ∈ l, ¬S x := by
  let P := fun t => BatchDistance.Chain p (fun x => t ≤ g x) (k+1) y
  have lim (t) (h : P t) : t ≤ g y := by
    cases h with
    | one r => exact r
    | next _ _ r => exact r
  by_cases ex : ∃ t, P t
  · right
    obtain ⟨z,v⟩ := ex
    obtain ⟨t,_,a,b⟩ := latest P (g y) ⟨z,lim z v,v⟩
    obtain ⟨l,nd,len,h⟩ := extract s og a
    refine ⟨l,nd,len,?_⟩
    rintro S ⟨u,r,d⟩ x m
    exact d x (h x m).1 (Nat.le_trans (b u (lim u r) r) (h x m).2)
  · exact .inl (fun _ ⟨t,r,_⟩ => ex ⟨t,r⟩)

theorem delayed (full : ∀ x, x ∈ xs) (og : ordered p g) (oc : ordered p c)
    (le : ∀ x, c x ≤ g x) {S : Mask α} (fixed : ∀ x, S x → g x = c x)
    (k : Nat) (y : α) (h : c y < run p xs g c k y) : risk p k g S y := by
  have w := witness full og oc le k (c y) y (Nat.le_refl _) h
  have lift {j z} (r : BatchDistance.Chain p (fun x => c x ≤ c y ∧ c y < g x) j z) :
      BatchDistance.Chain p (fun x => c y + 1 ≤ g x) j z := by
    induction r with
    | one a => exact .one a.2
    | next _ xy a ih => exact .next ih xy a.2
  refine ⟨_,lift w,?_⟩
  intro x r hi sx
  have := fixed x sx
  have := oc x y
  grind

theorem tailGain (full : ∀ x, x ∈ xs) (og : ordered p g) (oc : ordered p c)
    (le : ∀ x, c x ≤ g x) {S : Mask α} (fixed : ∀ x, S x → g x = c x)
    (M : Rank α) (d : α → Nat) (n k : Nat) :
    only M (earlier (key n d (run p xs g c k))) (earlier (key n d c)) (risk p k g S) := by
  intro y safe won
  have hi := Nat.le_of_not_gt (fun h => safe (delayed full og oc le fixed k y h))
  have lo (x : α) : c x ≤ run p xs g c k x := by
    cases k with
    | zero => exact le x
    | succ j => exact (down full og le j x).1
  refine Rank.smaller ?_ won
  intro x r
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right n (lo x)) _)
    (Nat.lt_of_lt_of_le r (Nat.add_le_add_right (Nat.mul_le_mul_right n hi) _))

def gains (M : Rank α) (u v : Rel α) := sizeOfMask (fun x => win M v x ∧ ¬win M u x)

theorem triangle (M : Rank α) (u v w : Rel α) (l : List α) :
    gains M u w l ≤ gains M u v l + gains M v w l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l h => simp only [gains,sizeOfMask,tally] at *; grind

def cap (M : Rank α) (p : Rel α) (xs : List α) (D : Nat) :=
  ∀ a b : α → Nat, (∀ x, b x ≤ a x) →
    (∀ S, Ext p (earlier (mix a b S))) → gains M (earlier a) (earlier b) xs ≤ D

variable {M : Rank α} {D : Nat} {a b : α → Nat}

theorem route (full : ∀ x, x ∈ xs) (bound : cap M p xs D)
    (A : Input p n a) (B : Input p n b) (pa : ∀ x, 0 < a x) (oc : ordered p c)
    (le : ∀ x, c x ≤ a x) {S : Mask α} (fixed : ∀ x, S x → a x = c x) (k : Nat) :
    gains M (earlier a) (earlier (key n b c)) xs ≤ k*D + sizeOfMask (risk p k a S) xs := by
  have G : Clock a 0 a := by
    exact ⟨fun x => by have := pa x; omega,fun _ _ _ h => h⟩
  obtain ⟨f,start,stop,steps⟩ := prefixPath (k := k) full B A G oc le
  have walk (i : Nat) (hi : i ≤ k) : gains M (earlier a) (earlier (f i)) xs ≤ i*D := by
    induction i with
    | zero =>
      have z (l : List α) : tally (fun _ _ => False) l = 0 := by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [tally,ih]
      rw [start]; simp [gains,sizeOfMask,z]
    | succ i ih =>
      obtain ⟨h,_,r⟩ := steps i hi
      have := bound _ _ h r
      have := ih (by omega)
      have := triangle M (earlier a) (earlier (f i)) (earlier (f (i+1))) xs
      rw [Nat.succ_mul]; omega
  have hi := walk k (Nat.le_refl _)
  rw [stop] at hi
  let u := earlier (key n b (run p xs a c k))
  let v := earlier (key n b c)
  have h : only M u v (risk p k a S) := tailGain full A.ord oc le fixed M b n k
  have tail (l : List α) : gains M u v l ≤ sizeOfMask (risk p k a S) l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => have := h x; simp only [gains,sizeOfMask,tally] at *; grind
  exact Nat.le_trans (triangle M (earlier a) u v xs) (Nat.add_le_add hi (tail xs))

theorem predict (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (bound : cap M p xs D)
    (A : Input p n a) (B : Input p n b) (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x)
    {S : Mask α} (fixed : ∀ x, S x → a x = b x) (k : Nat)
    (pick : sizeOfMask (risk p k b S) xs ≤ sizeOfMask (risk p k a S) xs) :
    gains M (earlier b) (earlier a) xs ≤ 2*(k*D + sizeOfMask (risk p k a S) xs) := by
  have oc := common A.ord B.ord
  have left := route full bound A A pa oc (fun _ => Nat.min_le_left _ _)
    (S := S) (by intro x h; simp [meet,fixed x h]) k
  have right := route full bound B A pb oc (fun _ => Nat.min_le_right _ _)
    (S := S) (by intro x h; simp [meet,fixed x h]) k
  let u := earlier a
  let v := earlier (key n a (meet a b))
  have eu : Ext p u := by
    refine ⟨⟨fun _ => Nat.lt_irrefl _,fun h j => Nat.lt_trans h j⟩,?_,fun h => A.ord _ _ h⟩
    intro x y ne; have := A.inj x y; unfold u earlier; grind
  have ev : Ext p v := by
    refine ⟨⟨fun _ => Nat.lt_irrefl _,fun h j => Nat.lt_trans h j⟩,?_,?_⟩
    · intro x y ne
      have h := A.inj x y
      have l : meet a b x < meet a b y → v x y := fun e => lex e (A.lim x)
      have r : meet a b y < meet a b x → v y x := fun e => lex e (A.lim y)
      unfold v earlier key at *; grind
    · exact fun h => lex (oc _ _ h) (A.lim _)
  have eq (l : List α) :
      gains M u v l + count M u allItems l = gains M v u l + count M v allItems l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [gains,count,sizeOfMask,tally,allItems] at *; grind
  have z := eq xs
  rw [total M eu nd full,total M ev nd full] at z
  have h := triangle M (earlier b) v u xs
  unfold u v at *
  omega

/-- VC dimension of the possible greedy answers suffices as the batch cap. -/
def shattered (M : Rank α) (p : Rel α) (W : Mask α) :=
  ∀ S : Mask α, ∃ u, Ext p u ∧ ∀ x, W x → (win M u x ↔ S x)

theorem vcCap (h : ∀ W, shattered M p W → sizeOfMask W xs ≤ D) :
    cap M p xs D := by
  intro a b le ok
  apply h
  intro S
  exact ⟨_,ok S,fun x w => cube M le S x w.2 w.1⟩

end
end LinearMatroid.WitnessAnchors
