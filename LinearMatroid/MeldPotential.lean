import LinearMatroid.MeldForest
import LinearMatroid.MeldLedger

namespace LinearMatroid.MeldForest
open Sync

def slots (m : Nat) := m.log2 + 1

theorem log_mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases h : a = 0
  · simp [h]
  exact (Nat.le_log2 (by omega : b ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le h) le)

theorem merge_log (x y : Nat) :
    slots (min x y) + (x+y+1).log2 ≤ (x+1).log2 + (y+1).log2 + 2 := by
  have half (a b : Nat) (le : a ≤ b) :
      (a+b+1).log2 ≤ (b+1).log2+1 := by
    have h := Nat.lt_log2_self (n:=b+1)
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega : a+b+1 ≠ 0)).mpr
    rw [Nat.pow_succ]; omega
  unfold slots
  rcases Nat.le_total x y with l|l
  · rw [Nat.min_eq_left l]
    have := half x y l
    have := log_mono (by omega : x ≤ x+1)
    omega
  · rw [Nat.min_eq_right l, Nat.add_comm x y]
    have := half y x l
    have := log_mono (by omega : y ≤ y+1)
    omega

def potential (f : Forest) := f.length + ((contents f).length+1).log2

theorem meld_price {g f : Forest} (h : Sound g) (c : Canonical f) :
    let y := meld g f
    y.2 + slots (min (contents g).length (contents f).length) + potential y.1 ≤
      potential g + potential f + 2 := by
  obtain ⟨_,p,b⟩ := meld_spec h c
  dsimp only [potential]
  rw [p.length_eq,List.length_append]
  have := merge_log (contents g).length (contents f).length
  omega

theorem insert_price (x : Nat) {f : Forest} (c : Canonical f) :
    (add x f).2 + potential (add x f).1 ≤ potential f + 2 := by
  obtain ⟨_,p,b⟩ := add_spec x c
  unfold potential
  rw [p.length_eq,List.length_cons]
  have u (n : Nat) : (n+1+1).log2 ≤ (n+1).log2 + 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega : n+1+1 ≠ 0)).mpr
    rw [Nat.pow_succ]
    have := Nat.lt_log2_self (n:=n+1)
    omega
  have := u (contents f).length
  omega

theorem slots_price (m b : Nat) (pos : 0 < b) :
    slots m ≤ 2 * charge m b := by
  have h := Nat.lt_log2_self (n:=m/b)
  have u := (Nat.div_lt_iff_lt_mul pos).mp h
  have e : m < 2^((m/b).log2+1+b) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
  by_cases z : m = 0
  · subst m; simp [slots,charge]; omega
  have t := (Nat.log2_lt z).mpr e
  have k := Nat.mul_le_mul_right (m/b).log2 pos
  unfold slots charge
  rw [Nat.mul_add b,Nat.mul_one]
  omega

theorem roots_le {f : Forest} (c : Canonical f) :
    f.length ≤ slots (contents f).length := by
  have aux (g : Forest) (hg : Canonical g) (l k : Nat)
      (lower : ∀ a ∈ g, l ≤ rank a) (upper : ∀ a ∈ g, rank a < k) :
      g.length ≤ k-l := by
    induction g generalizing l with
    | nil => simp
    | cons a g ih =>
      obtain ⟨r,h⟩ := List.pairwise_cons.mp hg.2
      have b := ih ⟨(List.forall_mem_cons.mp hg.1).2,h⟩ (rank a+1)
        (fun x hx => r x hx) (fun x hx => upper x (.tail a hx))
      have := lower a (.head _)
      have := upper a (.head _)
      rw [List.length_cons]; omega
  apply Nat.le_trans (aux f c 0 (slots (contents f).length) (fun _ _ => Nat.zero_le _) ?_)
    (by omega)
  intro a ha
  have le : (bag a).length ≤ (contents f).length := by
    obtain ⟨u,v,e⟩ := List.append_of_mem ha
    rw [e,contents_app,contents_cons,List.length_append,List.length_append]
    omega
  rw [power (c.1 a ha)] at le
  have := Nat.le_log2 (show (contents f).length ≠ 0 by
    have := Nat.pow_pos (n:=rank a) (by decide : 0<2); omega) |>.mpr le
  exact Nat.lt_succ_of_le this

def put : Bag → Forest → Forest × Nat
  | [], f => (f,0)
  | x::xs, f =>
    let a := add x f
    let b := put xs a.1
    (b.1,a.2+b.2)

theorem put_ok (xs : Bag) {f : Forest} (c : Canonical f) :
    let y := put xs f
    Canonical y.1 ∧ (contents y.1).Perm (xs ++ contents f) ∧
      y.2 + potential y.1 ≤ potential f + 2 * xs.length := by
  induction xs generalizing f with
  | nil => simp [put,c]
  | cons x xs ih =>
    obtain ⟨a,p,_⟩ := add_spec x c
    obtain ⟨b,q,d⟩ := ih a
    have h := insert_price x c
    simp only [put,List.length_cons,List.cons_append]
    exact ⟨b,q.trans ((p.append_left xs).trans List.perm_middle),by omega⟩

/-- A reported minimum can be cached at a link or meld using only the
old minima. After a rebuild it suffices to inspect the surviving roots. -/
def Minimum (xs : Bag) (x : Nat) := x ∈ xs ∧ ∀ y ∈ xs, x ≤ y

theorem cache_merge {xs ys : Bag} {x y : Nat} (a : Minimum xs x) (b : Minimum ys y) :
    Minimum (xs ++ ys) (min x y) := by
  constructor
  · rcases Nat.le_total x y with h|h
    · rw [Nat.min_eq_left h]; exact List.mem_append_left _ a.1
    · rw [Nat.min_eq_right h]; exact List.mem_append_right _ b.1
  · intro z hz
    rcases List.mem_append.mp hz with l|r
    · have := a.2 z l; omega
    · have := b.2 z r; omega

theorem cache_roots {f : Forest} {x : Nat} (h : Sound f)
    (a : Minimum (f.map root) x) : Minimum (contents f) x := by
  constructor
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp a.1
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    suffices ∀ u : Tree, root u ∈ bag u from this t
    intro u; induction u with
    | leaf => simp [bag,root]
    | fork l r ih _ => exact List.mem_append_left _ ih
  · intro y hy
    obtain ⟨t,ht,hy⟩ := List.mem_flatMap.mp hy
    exact Nat.le_trans (a.2 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) (root_le (h t ht) y hy)

end LinearMatroid.MeldForest
