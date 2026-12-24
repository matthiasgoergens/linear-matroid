import LinearMatroid.Online

/-! A binomial tree is recorded by its link history. In a fork the left
half contains the root, the right half is the highest-ranked child.
A strict occurrence order is needed for the sweep. Insertion and linking
themselves permit ties. -/
namespace LinearMatroid.MeldForest
open Sync

inductive Tree where
  | leaf (x : Nat)
  | fork (a b : Tree)

def rank : Tree → Nat
  | .leaf _ => 0
  | .fork a _ => rank a + 1

def root : Tree → Nat
  | .leaf x => x
  | .fork a _ => root a

def bag : Tree → Bag
  | .leaf x => [x]
  | .fork a b => bag a ++ bag b

def Good : Tree → Prop
  | .leaf _ => True
  | .fork a b => Good a ∧ Good b ∧ rank a = rank b ∧ root a ≤ root b

theorem power {a : Tree} (h : Good a) : (bag a).length = 2^rank a := by
  induction a with
  | leaf => rfl
  | fork a b ia ib =>
    rw [bag,List.length_append,ia h.1,ib h.2.1,rank,Nat.pow_succ,h.2.2.1]
    omega

theorem root_le {a : Tree} (h : Good a) : ∀ x ∈ bag a, root a ≤ x := by
  induction a with
  | leaf => simp [root,bag]
  | fork a b ia ib =>
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact ia h.1 x l
    · exact Nat.le_trans h.2.2.2 (ib h.2.1 x r)

def link (a b : Tree) := if root a ≤ root b then Tree.fork a b else Tree.fork b a

theorem link_spec {a b : Tree} (ha : Good a) (hb : Good b) (eq : rank a = rank b) :
    Good (link a b) ∧ rank (link a b) = rank a + 1 ∧
      (bag (link a b)).Perm (bag a ++ bag b) ∧ root (link a b) = min (root a) (root b) := by
  unfold link
  split
  next h => exact ⟨⟨ha,hb,eq,h⟩,rfl,.refl _,(Nat.min_eq_left h).symm⟩
  next h =>
    have le : root b ≤ root a := by omega
    exact ⟨⟨hb,ha,eq.symm,le⟩,by simp [rank,eq], List.perm_append_comm,(Nat.min_eq_right le).symm⟩

abbrev Forest := List Tree
def contents (f : Forest) := f.flatMap bag
def Sound (f : Forest) := ∀ a ∈ f, Good a
def Canonical (f : Forest) := Sound f ∧ f.Pairwise (fun a b => rank a < rank b)

@[simp] theorem contents_cons (a : Tree) (f : Forest) :
    contents (a::f) = bag a ++ contents f := rfl
@[simp] theorem contents_app (f g : Forest) :
    contents (f++g) = contents f ++ contents g := List.flatMap_append

/-- Cost counts only key comparisons, one per link. -/
def carry (x : Tree) : Forest → Forest × Nat
  | [] => ([x],0)
  | a::f =>
    if rank x < rank a then (x::a::f,0)
    else if rank x = rank a then
      let y := carry (link x a) f
      (y.1,y.2+1)
    else
      let y := carry x f
      (a::y.1,y.2)

theorem carry_spec (x : Tree) (f : Forest) (hx : Good x) (h : Canonical f) :
    let y := carry x f
    Canonical y.1 ∧ (contents y.1).Perm (bag x ++ contents f) ∧
    y.2 + y.1.length = f.length+1 ∧
    ∀ i, i ≤ rank x → (∀ a ∈ f, i ≤ rank a) → ∀ a ∈ y.1, i ≤ rank a := by
  induction f generalizing x with
  | nil => simp [carry,Canonical,Sound,hx,contents]
  | cons a f ih =>
    have ha := h.1 a (by simp)
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp h.2
    have hf : Canonical f := ⟨fun z hz => h.1 z (by simp [hz]),sorted⟩
    rw [carry]
    split
    next lt =>
      refine ⟨⟨List.forall_mem_cons.mpr ⟨hx,h.1⟩,List.pairwise_cons.mpr ⟨?_,h.2⟩⟩,.refl _,by simp,?_⟩
      · exact List.forall_mem_cons.mpr ⟨lt,fun z hz => Nat.lt_trans lt (less z hz)⟩
      · exact fun _ r s => List.forall_mem_cons.mpr ⟨r,s⟩
    next lt =>
      split
      next eq =>
        obtain ⟨g,e,p,_⟩ := link_spec hx ha eq
        obtain ⟨c,u,b,r⟩ := ih _ g hf
        refine ⟨c,u.trans ?_,?_,?_⟩
        · rw [contents_cons,←List.append_assoc]
          exact p.append_right _
        · dsimp; omega
        · exact fun i l s => r i (by omega) (fun z hz => s z (by simp [hz]))
      next neq =>
        obtain ⟨c,u,b,r⟩ := ih x hx hf
        refine ⟨⟨List.forall_mem_cons.mpr ⟨ha,c.1⟩,
          List.pairwise_cons.mpr ⟨r (rank a+1) (by omega) less,c.2⟩⟩,?_,?_,?_⟩
        · exact (u.append_left _).trans (List.perm_append_comm_assoc ..)
        · simp [b,Nat.add_left_comm,Nat.add_comm]
        · intro i l s
          obtain ⟨z,v⟩ := List.forall_mem_cons.mp s
          exact List.forall_mem_cons.mpr ⟨z,r i l v⟩

def meld : Forest → Forest → Forest × Nat
  | [],f => (f,0)
  | a::g,f =>
    let y := meld g f
    let z := carry a y.1
    (z.1,z.2+y.2)

theorem meld_spec {g f : Forest} (h : Sound g) (c : Canonical f) :
    let y := meld g f
    Canonical y.1 ∧ (contents y.1).Perm (contents g ++ contents f) ∧
      y.2 + y.1.length = g.length + f.length := by
  induction g with
  | nil => simp [meld,c,contents]
  | cons a g ih =>
    obtain ⟨ha,hg⟩ := List.forall_mem_cons.mp h
    obtain ⟨cy,p,b⟩ := ih hg
    obtain ⟨cz,q,d,_⟩ := carry_spec a _ ha cy
    simp only [meld,contents_cons,List.append_assoc,List.length_cons]
    exact ⟨cz,q.trans (p.append_left _),by omega⟩

def add (x : Nat) (f : Forest) := carry (.leaf x) f

theorem add_spec (x : Nat) {f : Forest} (h : Canonical f) :
    let y := add x f
    Canonical y.1 ∧ (contents y.1).Perm (x::contents f) ∧ y.2 + y.1.length = f.length+1 := by
  obtain ⟨c,p,b,_⟩ := carry_spec (.leaf x) f trivial h
  exact ⟨c,p,b⟩

/-- Stop at the first unmarked root. Its whole subtree is reused. -/
def boundary (m : Nat → Bool) : Tree → Forest
  | .leaf x => if m x then [] else [.leaf x]
  | .fork a b => if m (root a) then boundary m a ++ boundary m b else [.fork a b]

def Closed (m : Nat → Bool) := ∀ x y, x ≤ y → m y = true → m x = true

theorem boundary_spec {m : Nat → Bool} (down : Closed m) {a : Tree} (h : Good a) :
    Sound (boundary m a) ∧
    contents (boundary m a) = (bag a).filter (fun x => !m x) ∧
    (boundary m a).length ≤ 1 + rank a * ((bag a).countP m) := by
  induction a with
  | leaf x => cases e : m x <;> simp [boundary,Sound,contents,Good,bag,e]
  | fork a b ia ib =>
    by_cases hit : m (root a) = true
    · obtain ⟨sa,ea,na⟩ := ia h.1
      obtain ⟨sb,eb,nb⟩ := ib h.2.1
      rw [boundary,ite_eq_left hit,contents_app,bag,List.filter_append,ea,eb]
      refine ⟨List.forall_mem_append.mpr ⟨sa,sb⟩,rfl,?_⟩
      have mem : ∀ t : Tree, root t ∈ bag t := by
        intro t
        induction t with
        | leaf => simp [root,bag]
        | fork l r il ir => exact List.mem_append_left _ il
      have n := List.countP_pos_iff.mpr (show ∃ x ∈ bag a, m x = true from ⟨_,mem a,hit⟩)
      rw [List.length_append,List.countP_append,rank,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      rw [← h.2.2.1] at nb
      omega
    · have e : (bag (.fork a b)).filter (fun x => !m x) = bag (.fork a b) := by
        apply List.filter_eq_self.mpr
        intro x hx
        have ne : m x ≠ true := fun p => hit (down _ _ (root_le h x hx) p)
        simp [ne]
      rw [boundary,ite_eq_right hit,e]
      simp [Sound,h,contents, Nat.le_add_right]

end LinearMatroid.MeldForest

namespace LinearMatroid.MeldForest
open Sync Sync.Sweep

/-- Removing the rank-zero layer leaves a binomial forest with all
positive ranks decremented. The old parent uniquely determines its
removed rank-zero child because occurrence keys are distinct. -/
def Expansion (small big : Bag) : Prop :=
  ∃ c : Nat → Nat, (∀ x ∈ small, x < c x) ∧ (small ++ small.map c).Perm big

theorem Expansion.sub {s b : Bag} (h : Expansion s b) : s ⊆ b := by
  obtain ⟨_,_,p⟩ := h
  exact fun _ hx => p.subset (List.mem_append_left _ hx)

theorem Expansion.append {s t b d : Bag} (l : Expansion s b) (r : Expansion t d)
    (nd : (b++d).Nodup) : Expansion (s++t) (b++d) := by
  obtain ⟨f,h,p⟩ := l
  obtain ⟨g,j,q⟩ := r
  let c := fun x => if x ∈ s then f x else g x
  have left (x : Nat) (hx : x ∈ s) : c x = f x := by simp [c,hx]
  have right (x : Nat) (hx : x ∈ t) : c x = g x := by
    have ne : x ∉ s := fun hs => (List.nodup_append.mp nd).2.2 x
      (p.subset (List.mem_append_left _ hs)) x (q.subset (List.mem_append_left _ hx)) rfl
    simp [c,ne]
  refine ⟨c,List.forall_mem_append.mpr ⟨fun x hx => by rw [left x hx]; exact h x hx,
    fun x hx => by rw [right x hx]; exact j x hx⟩,?_⟩
  rw [List.map_append,List.map_congr_left left,List.map_congr_left right]
  apply List.Perm.trans _ (p.append q)
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc ..).append_left _

private theorem half_tree {a : Tree} (h : Good a) (nd : (bag a).Nodup)
    (pos : 0 < rank a) :
    ∃ t, Good t ∧ rank t + 1 = rank a ∧ root t = root a ∧ Expansion (bag t) (bag a) := by
  induction a with
  | leaf => exact (Nat.lt_irrefl 0 pos).elim
  | fork a b ia ib =>
    obtain ⟨ha,hb,e,lt⟩ := h
    obtain ⟨da,db,z⟩ := List.nodup_append.mp nd
    by_cases eq : rank a = 0
    · have eq' : rank b = 0 := e.symm.trans eq
      cases a with
      | fork => simp [rank] at eq
      | leaf x =>
        cases b with
        | fork => simp [rank] at eq'
        | leaf y =>
          have ne : x ≠ y := z x (by simp [bag]) y (by simp [bag])
          have le : x ≤ y := lt
          exact ⟨.leaf x,trivial,rfl,rfl,fun _ => y,by simp [bag]; omega,.refl _⟩
    obtain ⟨u,hu,eu,ru,pu⟩ := ia ha da (by omega)
    obtain ⟨v,hv,ev,rv,pv⟩ := ib hb db (by omega)
    exact ⟨.fork u v,⟨hu,hv,by omega,by rwa [ru,rv]⟩,
      by simp only [rank]; omega,ru,pu.append pv nd⟩

private theorem half_forest {f : Forest} (h : Canonical f) (nd : (contents f).Nodup)
    (pos : ∀ a ∈ f, 0 < rank a) :
    ∃ g, Canonical g ∧ Expansion (contents g) (contents f) ∧
      ∀ a ∈ g, ∃ b ∈ f, rank a + 1 = rank b := by
  induction f with
  | nil =>
    exact ⟨[],by simp [Canonical,Sound],⟨id,by simp [contents],.refl _⟩,by simp⟩
  | cons a f ih =>
    obtain ⟨ha,hf⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨l,r⟩ := List.pairwise_cons.mp h.2
    obtain ⟨da,df,_⟩ := List.nodup_append.mp nd
    obtain ⟨u,hu,e,_,p⟩ := half_tree ha da (pos a (by simp))
    obtain ⟨g,c,q,t⟩ := ih ⟨hf,r⟩ df (fun b hb => pos b (by simp [hb]))
    refine ⟨u::g,⟨List.forall_mem_cons.mpr ⟨hu,c.1⟩, List.pairwise_cons.mpr ⟨?_,c.2⟩⟩,
      p.append q nd,?_⟩
    · intro v hv
      obtain ⟨b,hb,eb⟩ := t v hv
      have := l b hb
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ⟨a,by simp,e⟩
      obtain ⟨b,hb,eb⟩ := t v hv
      exact ⟨b,by simp [hb],eb⟩

private theorem strip {f : Forest} (h : Canonical f) (nd : (contents f).Nodup)
    (ne : f ≠ []) :
    ∃ g, Canonical g ∧ ∃ r : Layer, (∀ x ∈ contents g, x < r.child x) ∧
      (extend r (contents g)).Perm (contents f) ∧ (contents g).length < (contents f).length := by
  have aux {a : Forest} {x : Option Nat} (c : Canonical a) (d : (contents a).Nodup)
      (pos : ∀ t ∈ a, 0 < rank t) (perm : (contents a ++ x.toList).Perm (contents f)) :
      ∃ g, Canonical g ∧ ∃ r : Layer, (∀ y ∈ contents g, y < r.child y) ∧
        (extend r (contents g)).Perm (contents f) ∧ (contents g).length < (contents f).length := by
    obtain ⟨g,cg,⟨u,lt,p⟩,_⟩ := half_forest c d pos
    refine ⟨g,cg,⟨u,x⟩,lt,(p.append_right _).trans perm,?_⟩
    have size := p.length_eq
    have total := perm.length_eq
    rw [List.length_append,List.length_map] at size
    rw [List.length_append] at total
    have z : 0 < (contents f).length := by
      cases f with
      | nil => contradiction
      | cons b l =>
        rw [contents_cons,List.length_append,power (h.1 b (by simp))]
        have := Nat.pow_pos (n:=rank b) (by decide : 0 < 2)
        omega
    omega
  cases f with
  | nil => contradiction
  | cons a f =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp h.2
    cases a with
    | fork a b =>
      apply aux (x:=none) h nd
      · exact List.forall_mem_cons.mpr ⟨Nat.succ_pos _,fun t ht =>
          Nat.lt_trans (Nat.succ_pos _) (l t ht)⟩
      · simp
    | leaf x =>
      apply aux (a:=f) (x:=some x) ⟨fun b hb => h.1 b (by simp [hb]),r⟩
        (List.nodup_append.mp nd).2.1 l
      exact List.perm_append_comm

theorem layout (f : Forest) (h : Canonical f) (nd : (contents f).Nodup) :
    ∃ rs, Decision.Layout (contents f) rs := by
  induction f using (measure (fun f => (contents f).length)).wf.induction with
  | h f ih =>
    by_cases e : f = []
    · subst f; exact ⟨[],trivial,.refl _⟩
    obtain ⟨g,c,r,o,p,l⟩ := strip h nd e
    have dg : (contents g).Nodup := (List.nodup_append.mp
      (List.nodup_append.mp (p.nodup_iff.mpr nd)).1).1
    obtain ⟨rs,hr,pr⟩ := ih g l c dg
    exact ⟨r::rs,⟨hr,fun x hx => o x (pr.subset hx)⟩,
      ((pr.append (pr.map r.child)).append_right _).trans p⟩

end LinearMatroid.MeldForest

namespace LinearMatroid.MeldForest
open Sync

/-- Below rank r a marked node exposes at most r children. At and above
that rank charge each intact block of 2^r nodes once. -/
private theorem boundary_large {m : Nat → Bool} (down : Closed m) (r : Nat) {a : Tree}
    (h : Good a) (hi : r ≤ rank a) :
    2^r * (boundary m a).length ≤
      2^r * (r * (bag a).countP m) + (bag a).length := by
  induction a with
  | leaf x =>
    have e := (boundary_spec down h).2.2
    simp only [rank,Nat.zero_mul,Nat.add_zero] at e hi
    rw [show r = 0 by omega]
    simpa [bag] using e
  | fork a b ia ib =>
    by_cases small : r = rank (.fork a b)
    · have e := (boundary_spec down h).2.2
      rw [←small] at e
      have z := Nat.mul_le_mul_left (2^r) e
      rw [Nat.mul_add,Nat.mul_one] at z
      rw [power h,←small]
      omega
    by_cases hit : m (root a) = true
    · have eq := h.2.2.1
      rw [rank] at small hi
      have l := ia h.1 (by omega)
      have q := ib h.2.1 (by omega)
      rw [boundary,ite_eq_left hit,List.length_append,bag,List.length_append,List.countP_append]
      simp only [Nat.mul_add]
      omega
    · rw [boundary,ite_eq_right hit,List.length_singleton,Nat.mul_one,power h]
      have := Nat.pow_le_pow_right (by decide : 2>0) hi
      omega

def pieces (m : Nat → Bool) (f : Forest) := f.flatMap (boundary m)

theorem pieces_spec {m : Nat → Bool} (down : Closed m) {f : Forest} (h : Sound f) :
    Sound (pieces m f) ∧ contents (pieces m f) = (contents f).filter (fun x => !m x) := by
  induction f with
  | nil => simp [Sound,pieces,contents]
  | cons a f ih =>
    obtain ⟨ha,hf⟩ := List.forall_mem_cons.mp h
    obtain ⟨s,e,_⟩ := boundary_spec down ha
    obtain ⟨u,v⟩ := ih hf
    change Sound (boundary m a ++ pieces m f) ∧ contents (boundary m a ++ pieces m f) = _
    rw [contents_app,e,v,contents_cons,List.filter_append]
    exact ⟨List.forall_mem_append.mpr ⟨s,u⟩,rfl⟩

private theorem pieces_split {m : Nat → Bool} (down : Closed m) (r : Nat) {f : Forest}
    (h : Sound f) :
    2^r * (pieces m f).length ≤
      2^r * (f.length + r * (contents f).countP m) + (contents f).length := by
  induction f with
  | nil => simp [pieces,contents]
  | cons a f ih =>
    obtain ⟨ha,hf⟩ := List.forall_mem_cons.mp h
    specialize ih hf
    have e : 2^r * (boundary m a).length ≤
        2^r * (1 + r * (bag a).countP m) + (bag a).length := by
      rw [Nat.mul_add,Nat.mul_one]
      rcases Nat.le_total r (rank a) with g|g
      · have := boundary_large down r ha g
        have pos : 0 < 2^r := Nat.pow_pos (by decide)
        omega
      · have u := Nat.le_trans (boundary_spec down ha).2.2
          (Nat.add_le_add_left (Nat.mul_le_mul_right ((bag a).countP m) g) 1)
        have v := Nat.mul_le_mul_left (2^r) u
        rw [Nat.mul_add,Nat.mul_one] at v
        omega
    change 2^r * (boundary m a ++ pieces m f).length ≤ _
    simp only [List.length_append,List.length_cons,contents_cons,List.countP_append,
      Nat.mul_add,Nat.mul_one] at e ih ⊢
    omega

theorem pieces_bound {m : Nat → Bool} (down : Closed m) {f : Forest}
    (h : Sound f) (pos : 0 < (contents f).countP m) :
    (pieces m f).length ≤ f.length + 2 * charge (contents f).length ((contents f).countP m) := by
  let n := (contents f).length
  let b := (contents f).countP m
  let r := (n/b).log2
  have u := pieces_split down r h
  have e : n < 2^r * (2*b) := by
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    exact (Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self
  change 2^r * (pieces m f).length ≤ 2^r * (f.length + r * b) + n at u
  change (pieces m f).length ≤ f.length + 2 * (b*(1+r))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (by decide : 0<2))
  rw [Nat.mul_add b,Nat.mul_one,Nat.mul_comm b r]
  rw [Nat.mul_add] at u
  rw [Nat.mul_add, Nat.mul_add 2 b, Nat.mul_add (2^r) (2*b)]
  have q := Nat.mul_le_mul_left (2^r) (by omega : r*b ≤ 2*(r*b))
  omega

def rebuild (m : Nat → Bool) (f : Forest) := meld (pieces m f) []

theorem rebuild_spec {m : Nat → Bool} (down : Closed m) {f : Forest}
    (h : Sound f) (pos : 0 < (contents f).countP m) :
    let y := rebuild m f
    Canonical y.1 ∧ (contents y.1).Perm ((contents f).filter (fun x => !m x)) ∧
    y.2 + y.1.length ≤ f.length + 2 * charge (contents f).length ((contents f).countP m) := by
  obtain ⟨s,e⟩ := pieces_spec down h
  obtain ⟨c,p,n⟩ := meld_spec s (f:=[]) (by simp [Canonical, Sound])
  have b := pieces_bound down h pos
  rw [e,show contents [] = [] from rfl,List.append_nil] at p
  exact ⟨c,p,Nat.le_trans (Nat.le_of_eq n) b⟩
end LinearMatroid.MeldForest

namespace LinearMatroid.MeldForest
open Sync

private theorem root_mem (a : Tree) : root a ∈ bag a := by
  induction a with
  | leaf => simp [bag,root]
  | fork a b ia ib => exact List.mem_append_left _ ia

private theorem boundary_congr {a : Tree} {m n : Nat → Bool}
    (eq : ∀ x ∈ bag a, m x = n x) : boundary m a = boundary n a := by
  induction a with
  | leaf x => simp [boundary,eq x (by simp [bag])]
  | fork a b ia ib =>
    obtain ⟨l,r⟩ := List.forall_mem_append.mp eq
    rw [boundary,boundary,l _ (root_mem a),ia l,ib r]

theorem rebuild_congr {f : Forest} {m n : Nat → Bool}
    (eq : ∀ x ∈ contents f, m x = n x) : rebuild m f = rebuild n f := by
  suffices e : pieces m f = pieces n f by rw [rebuild,rebuild,e]
  induction f with
  | nil => rfl
  | cons a f ih =>
    obtain ⟨l,r⟩ := List.forall_mem_append.mp eq
    change boundary m a ++ pieces m f = boundary n a ++ pieces n f
    rw [boundary_congr l,ih r]

private def below (d : Bag) (x : Nat) := d.any (fun y => decide (x ≤ y))

private theorem down (d : Bag) : Closed (below d) := by
  intro x y le h
  obtain ⟨z,hz,p⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨z,hz,decide_eq_true (Nat.le_trans le (of_decide_eq_true p))⟩

private theorem marked {xs d : Bag} {b : Nat} (nd : xs.Nodup)
    (sol : d.Perm (cut xs b).deleted) :
    (∀ x ∈ xs, below d x = decide (x ∈ d)) ∧
    xs.countP (below d) = min b xs.length ∧
    (xs.filter (fun x => !below d x)).Perm (cut xs b).live := by
  have p : ((cut xs b).deleted ++ (cut xs b).live).Perm xs := by
    simp only [cut,List.take_append_drop]
    exact List.mergeSort_perm _ _
  have sep : ∀ x ∈ (cut xs b).deleted, ∀ y ∈ (cut xs b).live, x < y := by
    have o : ((cut xs b).deleted ++ (cut xs b).live).Pairwise (· ≤ ·) := by
      simp only [cut,List.take_append_drop]
      exact (List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
        (by intros; simp_all; omega) (by intros; simp; omega) xs).imp (by simp)
    intro x hx y hy
    exact Nat.lt_of_le_of_ne ((List.pairwise_append.mp o).2.2 x hx y hy)
      ((List.nodup_append.mp (p.nodup_iff.mpr nd)).2.2 x hx y hy)
  have yes : ∀ x ∈ (cut xs b).deleted, below d x = true :=
    fun x hx => List.any_eq_true.mpr ⟨x,sol.symm.subset hx,by simp⟩
  have no : ∀ x ∈ (cut xs b).live, below d x ≠ true := by
    intro x hx e
    obtain ⟨y,hy,l⟩ := List.any_eq_true.mp e
    exact Nat.not_le_of_gt (sep y (sol.subset hy) x hx) (of_decide_eq_true l)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp (p.symm.subset hx) with l|r
    · simp [yes x l,sol.symm.subset l]
    · have e : x ∉ d := fun mem => no x r (yes x (sol.subset mem))
      simp [no x r,e]
  · rw [←p.countP_eq,List.countP_append,List.countP_eq_length.mpr yes,List.countP_eq_zero.mpr no]
    simp [cut]
  · have z := p.symm.filter (fun x => !below d x)
    rw [List.filter_append,List.filter_eq_nil_iff.mpr
      (show ∀ x ∈ (cut xs b).deleted, (!below d x) ≠ true from by
        intro x hx; simp [yes x hx]),
      List.filter_eq_self.mpr (show ∀ x ∈ (cut xs b).live, (!below d x) = true from by
        intro x hx; simp [no x hx]),List.nil_append] at z
    exact z

/-- Inspect only the selected marks. Membership uses identity, so the
only new key comparisons are the links in the consolidation. -/
def dropMarked (f : Forest) (d : Bag) : Forest × Nat :=
  if d = [] then (f,0) else rebuild (fun x => decide (x ∈ d)) f

theorem drop_spec {f : Forest} (c : Canonical f) (nd : (contents f).Nodup)
    {d : Bag} {b : Nat} (sol : d.Perm (cut (contents f) b).deleted) :
    let y := dropMarked f d
    Canonical y.1 ∧ (contents y.1).Perm (cut (contents f) b).live ∧
    y.2 + y.1.length ≤ f.length + 2*charge (contents f).length d.length := by
  obtain ⟨eq,n,p⟩ := marked nd sol
  have len := sol.length_eq
  simp only [cut,List.length_take,List.length_mergeSort] at len
  rw [←len] at n
  unfold dropMarked
  split
  next z =>
    subst d
    have h : (contents f).filter (fun x => !below [] x) = contents f :=
      List.filter_eq_self.mpr (by simp [below])
    rw [h] at p
    exact ⟨c,p,by dsimp; omega⟩
  next z =>
    rw [←rebuild_congr eq]
    obtain ⟨a,t,u⟩ := rebuild_spec (down d) c.1
      (show 0 < (contents f).countP (below d) by rw [n]; exact List.length_pos_iff.mpr z)
    rw [n] at u
    exact ⟨a,t.trans p,u⟩

/-- Any derived sweep layout supplies the actual marked set. Rebuilding
yields a canonical forest again, together with the same logical remainder
and the amortised link bound, even when the request exceeds occupancy. -/
theorem sweep_rebuild (f : Forest) (c : Canonical f) (nd : (contents f).Nodup) (b : Nat) :
    ∃ rs, Decision.Layout (contents f) rs ∧
      let d := (Decision.remove rs b).deleted
      let y := dropMarked f d
      Canonical y.1 ∧ (contents y.1).Nodup ∧
      Same ⟨contents y.1,d⟩ (cut (contents f) b) ∧
      (contents y.1).Perm (Decision.remove rs b).live ∧
      y.2 + y.1.length ≤ f.length + 2*charge (contents f).length d.length := by
  obtain ⟨rs,h⟩ := layout f c nd
  have r := Decision.remove_correct h b
  obtain ⟨good,p,e⟩ := drop_spec c nd r.2
  have n : (cut (contents f) b).live.Nodup :=
    (List.drop_sublist _ _).nodup ((List.mergeSort_perm _ _).nodup_iff.mpr nd)
  exact ⟨rs,h,good,p.nodup_iff.mpr n,⟨p,r.2⟩,p.trans r.1.symm,e⟩

end LinearMatroid.MeldForest

namespace LinearMatroid.MeldForest
open Sync

/-- Number of link-history constructors inspected, stopping at each
unmarked root. Charge an unmarked piece or a marked singleton at each leaf. -/
def visits (m : Nat → Bool) : Tree → Nat
  | .leaf _ => 1
  | .fork a b => if m (root a) then 1 + visits m a + visits m b else 1

private theorem visit_tree (m : Nat → Bool) (a : Tree) :
    visits m a + 1 ≤ 2 * ((boundary m a).length + (bag a).countP m) := by
  induction a with
  | leaf x => cases h : m x <;> simp [visits,boundary,bag,h]
  | fork a b l r =>
    cases h : m (root a) <;>
      simp [visits,boundary,bag,h,List.countP_append] <;> omega

private theorem visit_all (m : Nat → Bool) (f : Forest) :
    (f.map (visits m)).sum + f.length ≤
      2 * ((pieces m f).length + (contents f).countP m) := by
  induction f with
  | nil => simp [contents,pieces]
  | cons a f ih =>
    have := visit_tree m a
    simp only [pieces,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      List.length_cons,contents_cons,List.countP_append] at *
    omega

def visitCount (f : Forest) (d : Bag) :=
  if d = [] then 0 else (f.map (visits (fun x => decide (x ∈ d)))).sum

theorem visit_bound {f : Forest} (c : Canonical f) (nd : (contents f).Nodup)
    {d : Bag} {b : Nat} (sol : d.Perm (cut (contents f) b).deleted) :
    visitCount f d ≤ f.length + 6 * charge (contents f).length d.length := by
  unfold visitCount
  split
  · omega
  next ne =>
    obtain ⟨eq,n,_⟩ := marked nd sol
    have len := sol.length_eq
    simp only [cut,List.length_take,List.length_mergeSort] at len
    rw [←len] at n
    have num := pieces_bound (down d) c.1
      (show 0 < (contents f).countP (below d) by rw [n]; exact List.length_pos_iff.mpr ne)
    have v := visit_all (below d) f
    have congr (a : Tree) (e : ∀ x ∈ bag a, below d x = decide (x ∈ d)) :
        visits (below d) a = visits (fun x => decide (x ∈ d)) a := by
      induction a with
      | leaf => rfl
      | fork a b l r =>
        obtain ⟨el,er⟩ := List.forall_mem_append.mp e
        rw [visits,visits,el _ (root_mem a),l el,r er]
    have ee := List.map_congr_left (l:=f) (f:=visits (below d))
      (g:=visits (fun x => decide (x ∈ d)))
      (fun a ha => congr a (fun x hx => eq x (List.mem_flatMap.mpr ⟨a,ha,hx⟩)))
    rw [ee,n] at v
    rw [n] at num
    have u : d.length ≤ charge (contents f).length d.length := by
      unfold charge; rw [Nat.mul_add,Nat.mul_one]; omega
    omega

end LinearMatroid.MeldForest
