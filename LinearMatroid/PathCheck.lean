import LinearMatroid.Sync

/-! A direct specification of the path checker in check_laminar.py.
Each batch inserts all arrivals before deleting minima. The size recurrence
also handles excessive pop requests by truncation. -/
namespace LinearMatroid.PathCheck
open Sync

abbrev Steps := List (Bag × Nat)

def play (q : Bag) (s : Steps) : Bag :=
  s.foldl (fun b p => (cut (b ++ p.1) p.2).live) q

def arrivals (s : Steps) : Bag := s.flatMap Prod.fst
def requests (s : Steps) : Nat := (s.map Prod.snd).sum
def size (n : Nat) (s : Steps) : Nat := s.foldl (fun b p => b + p.1.length - p.2) n
def removed (s : Steps) : Bag := (arrivals s).filter (fun x => !(play [] s).contains x)
def slots (q : Bag) (s : Steps) := size q.length s - (play [] s).length
def drops (q : Bag) (s : Steps) := q.length + (removed s).length - slots q s

private theorem lastStep (q : Bag) (s : Steps) (x : Bag × Nat) :
    play q (s ++ [x]) = (cut (play q s ++ x.1) x.2).live := by
  simp [play]

theorem occupancy (q : Bag) (s : Steps) : (play q s).length = size q.length s := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [List.reverse_cons,lastStep]
    simp [cut, ih,size]

private theorem partition (s : Steps) :
    ∃ d : Bag, (play [] s ++ d).Perm (arrivals s) := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => exact ⟨[],.refl _⟩
  | cons x r ih =>
    obtain ⟨d,hd⟩ := ih
    rw [List.reverse_cons,lastStep]
    let l := play [] r.reverse ++ x.1
    have pc : ((cut l x.2).live ++ (cut l x.2).deleted).Perm l := by
      apply List.perm_append_comm.trans
      simp only [cut,List.take_append_drop]
      exact List.mergeSort_perm _ _
    refine ⟨(cut l x.2).deleted ++ d,?_⟩
    rw [← List.append_assoc]
    apply (pc.append_right d).trans
    have h : arrivals (r.reverse ++ [x]) = arrivals r.reverse ++ x.1 := by simp [arrivals]
    rw [h]
    apply List.Perm.trans _ (hd.append_right _)
    simp only [l,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

theorem difference (s : Steps) (nd : (arrivals s).Nodup) :
    (play [] s ++ removed s).Perm (arrivals s) := by
  obtain ⟨d,h⟩ := partition s
  have nd' := h.nodup_iff.mpr nd
  have np : (play [] s).Nodup := (List.sublist_append_left _ _).nodup nd'
  have p : (play [] s).Perm ((arrivals s).filter (play [] s).contains) := by
    apply (List.perm_ext_iff_of_nodup np (List.filter_sublist.nodup nd)).mpr
    intro x
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun hx => ⟨h.subset (List.mem_append_left _ hx),hx⟩,And.right⟩
  exact (p.append_right _).trans (List.filter_append_perm _ _)

/-- Both the threshold count and the total occupancy follow this recurrence. -/
private theorem reflect (f : Bag → Nat) (nil : f [] = 0)
    (add : ∀ a b, f (a ++ b) = f a + f b)
    (pop : ∀ a k, f (cut a k).live = f a - k) (q : Bag) (s : Steps) :
    f (play q s) = max (f (play [] s)) (f q + f (arrivals s) - requests s) := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => simp [play,arrivals,requests,nil]
  | cons x r ih =>
    have a : arrivals (r.reverse ++ [x]) = arrivals r.reverse ++ x.1 := by simp [arrivals]
    have b : requests (r.reverse ++ [x]) = requests r.reverse + x.2 := by simp [requests]
    rw [List.reverse_cons,lastStep,lastStep,pop,pop,add,add,a,add,b,ih]
    omega

/-- Every path, for every incoming bag. Distinct arrivals allow set
difference as in Python. The input itself need not be sorted or distinct. -/
theorem path (q : Bag) (s : Steps) (nd : (arrivals s).Nodup) :
    (play [] s).length ≤ size q.length s ∧
    slots q s ≤ q.length ∧
    drops q s = min (requests s) (q.length + (removed s).length) ∧
    (play [] s ++ (cut (q ++ removed s) (drops q s)).live).Perm (play q s) := by
  have d := difference s nd
  have len := d.length_eq
  rw [List.length_append] at len
  have occ := reflect List.length rfl (fun _ _ => List.length_append) (by intros; simp [cut])
  have e := occ q s
  have e0 := occ [] s
  rw [List.length_nil,Nat.zero_add] at e0
  rw [occupancy q] at e
  have dr : drops q s = min (requests s) (q.length + (removed s).length) := by
    unfold drops slots
    omega
  refine ⟨by omega,by unfold slots; omega,dr,?_⟩
  apply perm_of_low
  intro t
  have p := low_perm d t
  rw [low_app] at p
  rw [low_app,(low_cut _ _ t).1,low_app,dr,
    reflect (low t) rfl (low_app t) (fun a k => (low_cut a k t).1) q s]
  have := low_le t q
  have := low_le t (removed s)
  omega

private theorem sorted (a : Bag) : a.mergeSort.Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intros; simp_all; omega) (by intros; simp; omega) a).imp (by simp)

/-- The checker's literal equality also holds whenever at least one
batch is processed, since then the final full bag is already sorted. -/
theorem path_sorted (q : Bag) (s : Steps) (nd : (arrivals s).Nodup) (ne : s ≠ []) :
    (play [] s ++ (cut (q ++ removed s) (drops q s)).live).mergeSort = play q s := by
  have z : (play q s).Pairwise (· ≤ ·) := by
    rw [← List.reverse_reverse s] at ne ⊢
    generalize s.reverse = r at ne ⊢
    cases r with
    | nil => simp_all
    | cons x r =>
      rw [List.reverse_cons,lastStep]
      exact (sorted _).drop
  exact List.Perm.eq_of_pairwise (by intros; omega) (sorted _) z
    ((List.mergeSort_perm _ _).trans (path q s nd).2.2.2)

end LinearMatroid.PathCheck
