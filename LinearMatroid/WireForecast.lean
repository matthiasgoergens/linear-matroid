import LinearMatroid.GapCode

/-! Causal rank forecasts with a global ledger of cut wires.
The same wire can occur on arbitrarily many paths and in many requests. -/
namespace LinearMatroid.WireForecast
open GapCode

abbrev Path := List Nat
abbrev Book := List (Nat × Nat)

variable (p q : Nat → Nat)

/-- The endpoints of each successive wire have consistent prices. -/
inductive Walk : Nat → Path → Nat → Prop where
  | stop (s) : Walk s [] s
  | step {i t xs} : p i ≤ q i → Walk (q i) xs t → Walk (p i) (i::xs) t

theorem bounds {s t i xs} (w : Walk p q s xs t) (h : i ∈ xs) :
    s ≤ p i ∧ q i ≤ t ∧ s ≤ t := by
  induction w with
  | stop => simp at h
  | @step j t ys le rest ih =>
    have mono {a b zs} (v : Walk p q a zs b) : a ≤ b := by
      induction v with
      | stop => exact Nat.le_refl _
      | step h _ hl => exact Nat.le_trans h hl
    have := mono rest
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m; omega

theorem cross {s t z xs} (w : Walk p q s xs t) (a : s ≤ z) (b : z < t) :
    ∃ i ∈ xs, p i ≤ z ∧ z < q i := by
  induction w with
  | stop => omega
  | @step i t ys le rest ih =>
    by_cases h : z < q i
    · exact ⟨i,by simp,a,h⟩
    obtain ⟨j,m,u,v⟩ := ih (by omega) b
    exact ⟨j,List.mem_cons_of_mem _ m,u,v⟩

structure Offer where
  z : Nat
  path : Path

structure Request where
  lo : Nat
  hi : Nat
  t : Nat
  menu : List Offer

def valid (edges : List Nat) (d : Nat) (r : Request) :=
  r.lo ≤ r.t ∧ r.t ≤ r.hi ∧
  r.menu.Pairwise (fun a b => a.z ≤ b.z) ∧
  (∀ a ∈ r.menu, a.path ⊆ edges ∧ a.path.length ≤ 2^d ∧
    ∃ s ≤ a.z, Walk p q s a.path r.t) ∧
  ∃ a ∈ r.menu, a.z ≤ r.hi ∧ ∃ s, r.lo ≤ s ∧ Walk p q s a.path r.t

def safe (book : Book) := ∀ e ∈ book, p e.1 ≤ e.2 ∧ e.2 < q e.1

def touches (r : Request) (i : Nat) : Bool :=
  r.menu.any fun a => a.path.contains i

def saved (r : Request) (book : Book) : Nat :=
  ((book.filter fun e => touches r e.1).map Prod.snd).foldr max 0

theorem saved_bounds (r : Request) (b : Book) (ok : safe p q b)
    (v : ∀ a ∈ r.menu, ∃ s, Walk p q s a.path r.t) :
    saved r b ≤ r.t ∧ ∀ a ∈ r.menu, ∀ e ∈ b, e.1 ∈ a.path → e.2 ≤ saved r b := by
  induction b with
  | nil => simp [saved]
  | cons e b ih =>
    obtain ⟨u,f⟩ := ih (fun x h => ok x (by simp [h]))
    by_cases h : touches r e.1 = true
    · have eq : saved r (e::b) = max e.2 (saved r b) := by simp [saved,h]
      rw [eq]
      obtain ⟨a,m,n⟩ : ∃ a ∈ r.menu, e.1 ∈ a.path := by simpa [touches] using h
      obtain ⟨s,w⟩ := v a m
      have := bounds p q w n
      have := ok e (by simp)
      refine ⟨by omega, ?_⟩
      intro c k x l z
      rcases List.mem_cons.mp l with rfl|g
      · omega
      · have := f c k x g z; omega
    · have eq : saved r (e::b) = saved r b := by simp [saved,h]
      rw [eq]
      refine ⟨u, ?_⟩
      intro c k x l z
      rcases List.mem_cons.mp l with rfl|g
      · exact False.elim (h (by simp only [touches,List.any_eq_true,List.contains_iff_mem]; exact ⟨c,k,z⟩))
      · exact f c k x g z

def live (b : Book) (a : Offer) := ∀ e ∈ b, e.1 ∉ a.path

/-- The menu, path positions, and ledger are public. No prices are read. -/
inductive Scan (d : Nat) : Book → List Offer → Bits → Nat → Book → Prop where
  | take {b a xs} : live b a → Scan d b (a::xs) [false] a.z b
  | skip {b a xs w z c} : ¬live b a → Scan d b xs w z c → Scan d b (a::xs) w z c
  | cut {b a xs w z c i j} : live b a → j < 2^d → a.path[j]? = some i →
      Scan d ((i,a.z)::b) xs w z c →
      Scan d b (a::xs) (true :: (bits d j ++ w)) z c

def clean (edges : List Nat) (b : Book) :=
  safe p q b ∧ (b.map Prod.fst).Nodup ∧ b.map Prod.fst ⊆ edges

theorem scan (edges : List Nat) (d : Nat) (r : Request) (v : valid p q edges d r)
    (b : Book) (ok : clean p q edges b) (xs : List Offer) (sub : xs ⊆ r.menu)
    (ord : xs.Pairwise (fun a b => a.z ≤ b.z))
    (hit : ∃ a ∈ xs, live b a ∧ a.z ≤ r.hi ∧ ∃ s, r.lo ≤ s ∧ Walk p q s a.path r.t) :
    ∃ w z c, Scan d b xs w z c ∧ r.lo ≤ z ∧ z ≤ r.hi ∧ clean p q edges c ∧
      w.length + (d+1)*b.length ≤ 1 + (d+1)*c.length := by
  induction xs generalizing b with
  | nil => simp at hit
  | cons a xs ih =>
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp ord
    have st : xs ⊆ r.menu := List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) sub
    obtain ⟨x,hx,hb,hu,s,sl,walk⟩ := hit
    obtain ⟨inc,len,t,tz,wt⟩ := v.2.2.2.1 a (sub (by simp))
    by_cases h : live b a
    · by_cases small : a.z < r.lo
      · obtain ⟨i,m,lt,gt⟩ := cross p q wt tz (Nat.lt_of_lt_of_le small v.1)
        obtain ⟨j,pos⟩ := List.getElem?_of_mem m
        have hx' : x ∈ xs := by
          rcases List.mem_cons.mp hx with rfl|hh
          · have := bounds p q walk m; omega
          · exact hh
        have nx : i ∉ x.path := by
          intro l
          have := bounds p q walk l
          omega
        have hb' : live ((i,a.z)::b) x := by
          intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact nx
          · exact hb e he
        have fresh : i ∉ b.map Prod.fst := by
          intro mem
          obtain ⟨e,g,rfl⟩ := List.mem_map.mp mem
          exact h e g m
        have ok' : clean p q edges ((i,a.z)::b) := by
          refine ⟨?_,List.nodup_cons.mpr ⟨fresh,ok.2.1⟩,List.cons_subset.mpr ⟨inc m,ok.2.2⟩⟩
          intro e he
          rcases List.mem_cons.mp he with rfl|he
          · exact ⟨lt,gt⟩
          · exact ok.1 e he
        obtain ⟨w,z,c,dec,lo,hi,g,cost⟩ :=
          ih _ ok' st tail ⟨x,hx',hb',hu,s,sl,walk⟩
        refine ⟨_,z,c,.cut h (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp pos).choose len) pos dec,lo,hi,g,?_⟩
        simp only [List.length_cons,List.length_append,bits_len,Nat.mul_succ] at *
        omega
      · have up : a.z ≤ r.hi := by
          rcases List.mem_cons.mp hx with rfl|hh
          · exact hu
          · exact Nat.le_trans (ord _ hh) hu
        exact ⟨_,_,_,.take h,by omega,up,ok,by simp⟩
    · have hx' := (List.mem_cons.mp hx).resolve_left (by intro eq; subst x; contradiction)
      obtain ⟨w,z,c,dec,lo,hi,g,cost⟩ := ih _ ok st tail ⟨x,hx',hb,hu,s,sl,walk⟩
      exact ⟨_,_,_,.skip h dec,lo,hi,g,cost⟩

inductive Replay (d : Nat) : Book → List Request → Bits → Prop where
  | done (b) : Replay d b [] []
  | reuse {b r rs w} : r.lo ≤ saved r b → saved r b ≤ r.hi →
      Replay d b rs w → Replay d b (r::rs) (false::w)
  | ask {b r rs w z c u} : Scan d b r.menu w z c → r.lo ≤ z → z ≤ r.hi →
      Replay d c rs u → Replay d b (r::rs) (true::(w ++ u))

theorem code (edges : List Nat) (d : Nat) (rs : List Request)
    (v : ∀ r ∈ rs, valid p q edges d r) (b : Book) (ok : clean p q edges b) :
    ∃ w, Replay d b rs w ∧ w.length + (d+1)*b.length ≤ 2*rs.length + (d+1)*edges.length := by
  induction rs generalizing b with
  | nil =>
    have h := ok.2.1.length_le_of_subset ok.2.2
    rw [List.length_map] at h
    exact ⟨[],.done _,by simpa using Nat.mul_le_mul_left (d+1) h⟩
  | cons r rs ih =>
    have u := v r (by simp)
    have t := fun x h => v x (List.mem_cons_of_mem r h)
    obtain ⟨up,f⟩ := saved_bounds p q r b ok.1 (by
      intro a m
      obtain ⟨_,_,s,_,w⟩ := u.2.2.2.1 a m
      exact ⟨s,w⟩)
    by_cases h : r.lo ≤ saved r b
    · obtain ⟨w,dec,cost⟩ := ih t b ok
      exact ⟨_,.reuse h (Nat.le_trans up u.2.1) dec,by simp only [List.length_cons]; omega⟩
    obtain ⟨a,m,hi,s,lo,walk⟩ := u.2.2.2.2
    have av : live b a := by
      intro e he l
      have := f a m e he l
      have := ok.1 e he
      have := bounds p q walk l
      omega
    obtain ⟨w,z,c,dec,l,g,ok',cost⟩ := scan p q edges d r u b ok _ (List.Subset.refl _)
      u.2.2.1 ⟨a,m,av,hi,s,lo,walk⟩
    obtain ⟨y,rest,cost'⟩ := ih t c ok'
    exact ⟨_,.ask dec l g rest,by simp only [List.length_cons,List.length_append]; omega⟩

/-- The public menu and a tape prefix determine both output and next ledger. -/
theorem unique {d b xs w z c} (s : Scan d b xs w z c) {u y a} (t : Scan d b xs u y a)
    {r l : Bits} (eq : w ++ r = u ++ l) : z = y ∧ c = a ∧ r = l := by
  induction s generalizing u y a with
  | take h =>
    cases t with
    | take => simp_all
    | skip g => contradiction
    | cut => simp at eq
  | skip h _ ih =>
    cases t with
    | take g => contradiction
    | skip _ v => exact ih v eq
    | cut g => contradiction
  | cut h m pos _ ih =>
    cases t with
    | take => simp at eq
    | skip g => contradiction
    | cut _ n pt v =>
      simp only [List.cons_append,List.cons.injEq,List.append_assoc] at eq
      obtain ⟨rfl,tail⟩ := bits_read _ _ _ _ _ m n eq.2
      rw [pos] at pt
      cases pt
      exact ih v tail

theorem budget (edges : List Nat) (d : Nat) (rs : List Request)
    (v : ∀ r ∈ rs, valid p q edges d r) :
    ∃ w, Replay d [] rs w ∧ w.length ≤ 2*rs.length + (d+1)*edges.length := by
  simpa using code p q edges d rs v [] (by simp [clean,safe])

end LinearMatroid.WireForecast
