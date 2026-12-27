import LinearMatroid.WireForecast

/-! Path-dependent prefix codes for the cut ledger. See SEPARATOR_WIRES.md. -/
namespace LinearMatroid.CodedWire
open WireForecast GapCode

structure Codec where
  word : Path → Nat → Bits
  price : Nat → Nat
  read : ∀ {xs : Path} {i j : Nat} {a b : Bits}, i ∈ xs → j ∈ xs →
    word xs i ++ a = word xs j ++ b → i = j ∧ a = b

def bill (d : Codec) (xs : List Nat) := (xs.map fun i => (d.price i + 1)).sum

theorem subset_bill (d : Codec) {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    bill d xs ≤ bill d ys := by
  induction xs generalizing ys with
  | nil => simp [bill]
  | cons x xs ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub (by simp : x ∈ x::xs))
    obtain ⟨abs,nd⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ u ++ v := by
      intro z m
      have h := sub (List.mem_cons_of_mem x m)
      simp only [List.mem_append,List.mem_cons] at *
      rcases h with g|rfl|g
      · exact .inl g
      · contradiction
      · exact .inr g
    have := ih nd small
    simp only [bill,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at *
    omega

variable (p q : Nat → Nat)

def admissible (edges : List Nat) (d : Codec) (r : Request) :=
  r.lo ≤ r.t ∧ r.t ≤ r.hi ∧
  r.menu.Pairwise (fun a b => a.z ≤ b.z) ∧
  (∀ a ∈ r.menu, a.path ⊆ edges ∧ (∀ i ∈ a.path, (d.word a.path i).length ≤ d.price i) ∧
    ∃ s ≤ a.z, Walk p q s a.path r.t) ∧
  ∃ a ∈ r.menu, a.z ≤ r.hi ∧ ∃ s, r.lo ≤ s ∧ Walk p q s a.path r.t

inductive Scan (d : Codec) : Book → List Offer → Bits → Nat → Book → Prop where
  | take {b a xs} : live b a → Scan d b (a::xs) [false] a.z b
  | skip {b a xs w z c} : ¬live b a → Scan d b xs w z c → Scan d b (a::xs) w z c
  | cut {b a xs w z c i} : live b a → i ∈ a.path →
      Scan d ((i,a.z)::b) xs w z c →
      Scan d b (a::xs) (true :: (d.word a.path i ++ w)) z c

theorem scan (edges : List Nat) (d : Codec) (r : Request) (v : admissible p q edges d r)
    (b : Book) (ok : clean p q edges b) (xs : List Offer) (sub : xs ⊆ r.menu)
    (ord : xs.Pairwise (fun a b => a.z ≤ b.z))
    (hit : ∃ a ∈ xs, live b a ∧ a.z ≤ r.hi ∧ ∃ s, r.lo ≤ s ∧ Walk p q s a.path r.t) :
    ∃ w z c, Scan d b xs w z c ∧ r.lo ≤ z ∧ z ≤ r.hi ∧ clean p q edges c ∧
      w.length + bill d (b.map Prod.fst) ≤ 1 + bill d (c.map Prod.fst) := by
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
        refine ⟨_,z,c,.cut h m dec,lo,hi,g,?_⟩
        have := len i m
        simp only [List.length_cons,List.length_append,bill,List.map_cons,List.sum_cons] at cost ⊢
        omega
      · have up : a.z ≤ r.hi := by
          rcases List.mem_cons.mp hx with rfl|hh
          · exact hu
          · exact Nat.le_trans (ord _ hh) hu
        exact ⟨_,_,_,.take h,by omega,up,ok,by simp⟩
    · have hx' := (List.mem_cons.mp hx).resolve_left (by intro eq; subst x; contradiction)
      obtain ⟨w,z,c,dec,lo,hi,g,cost⟩ := ih _ ok st tail ⟨x,hx',hb,hu,s,sl,walk⟩
      exact ⟨_,_,_,.skip h dec,lo,hi,g,cost⟩

inductive Replay (d : Codec) : Book → List Request → Bits → Prop where
  | done (b) : Replay d b [] []
  | reuse {b r rs w} : r.lo ≤ saved r b → saved r b ≤ r.hi →
      Replay d b rs w → Replay d b (r::rs) (false::w)
  | ask {b r rs w z c u} : Scan d b r.menu w z c → r.lo ≤ z → z ≤ r.hi →
      Replay d c rs u → Replay d b (r::rs) (true::(w ++ u))

theorem code (edges : List Nat) (d : Codec) (rs : List Request)
    (v : ∀ r ∈ rs, admissible p q edges d r) (b : Book) (ok : clean p q edges b) :
    ∃ w, Replay d b rs w ∧ w.length + bill d (b.map Prod.fst) ≤ 2*rs.length + bill d edges := by
  induction rs generalizing b with
  | nil =>
    have h := subset_bill d ok.2.1 ok.2.2
    exact ⟨[],.done _,by simpa using h⟩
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
  | cut h m _ ih =>
    cases t with
    | take => simp at eq
    | skip g => contradiction
    | cut _ n v =>
      simp only [List.cons_append,List.cons.injEq,List.append_assoc] at eq
      obtain ⟨rfl,tail⟩ := d.read m n eq.2
      exact ih v tail

theorem budget (edges : List Nat) (d : Codec) (rs : List Request)
    (v : ∀ r ∈ rs, admissible p q edges d r) :
    ∃ w, Replay d [] rs w ∧ w.length ≤ 2*rs.length + bill d edges := by
  simpa [bill] using code p q edges d rs v [] (by simp [clean,safe])

/-- Reorder the path for signalling only. Each wire is named by
its first position in the reordered list. -/
def ranked (order : Path → Path) (covers : ∀ xs, xs ⊆ order xs)
    (limit : Nat → Nat) : Codec where
  word xs i := unary ((order xs).idxOf i)
  price i := limit i + 1
  read := by
    intro xs i j a b hi hj eq
    obtain ⟨same,tail⟩ := unary_read _ _ _ _ eq
    have f := List.idxOf_lt_length_iff.mpr (covers xs hi)
    have g := List.idxOf_lt_length_iff.mpr (covers xs hj)
    refine ⟨?_,tail⟩
    calc
      i = (order xs)[(order xs).idxOf i] := (List.getElem_idxOf f).symm
      _ = (order xs)[(order xs).idxOf j] := by simp only [same]
      _ = j := List.getElem_idxOf g

theorem ranked_cost (order : Path → Path) (covers : ∀ xs, xs ⊆ order xs)
    (limit : Nat → Nat) {xs : Path} {i : Nat} (h : (order xs).idxOf i ≤ limit i) :
    ((ranked order covers limit).word xs i).length ≤ (ranked order covers limit).price i := by
  have len (k : Nat) : (unary k).length = k+1 := by induction k <;> simp [unary, *]
  simpa [ranked,len] using h

end LinearMatroid.CodedWire
