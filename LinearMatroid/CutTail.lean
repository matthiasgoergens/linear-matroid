import LinearMatroid.CutOrder

namespace LinearMatroid.CutOrder
open CutFamily CutFollow CutCount CutBound Runnable
variable {d s thr : Nat}

/-- The answer is public even if the input is withheld. -/
theorem public_optimum (hd : 0 < d) (hs : 0 < s)
    (z : List (List Nat)) (hz : z ∈ zs d s) (x : Nat) (xe : x ∈ E d s) :
    Wins (pub d s).r (pos d s z) [] (E d s) x ↔ x ∈ B d s := by
  have nd : (E d s).Nodup := List.nodup_range
  have ok := zs_ok z hz
  exact HomeQuota.wins_on (home d s) (E d s) (B d s) nd (nd.filter _)
    (fun _ h => (List.mem_filter.mp h).1) (pos d s z)
    (fun u v hu hv => pos_inj hd hs ok u v (List.mem_range.mp hu) (List.mem_range.mp hv))
    (order hd hs ok) x xe

/-- Any subset on which the reports are correct and short is exponentially
small. There is no condition on the other transcripts. -/
theorem fast_success (hd : 0 < d) (hs : 0 < s) (small : thr < 5 * m d s)
    (tr : List (List Nat) → List Bool) (g : List Bool → List (List Nat × List Nat))
    (e t k : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + k + 2 ≤ e * (L d * s * d / 2))
    (A : List (List (List Nat))) (sub : A.Sublist (zs d s))
    (good : ∀ z ∈ A, (tr z).length ≤ t ∧
      CutTask.Valid (pub d s).r (pos d s z) thr (g (tr z)) (E d s) ∧ Det (g (tr z))) :
    2 ^ (k + 1) * A.length ≤ (zs d s).length := by
  have few := DecodeBound.few_fast A (zs_nodup.sublist sub) tr g
    (advs (L d * s * d) (L d * s * d / 2) d) (dec d s) (by
      intro z hz
      have ok := zs_ok z (sub.subset hz)
      obtain ⟨_, v, dt⟩ := good z hz
      exact ⟨table d s z (g (tr z)), table_mem hd hs ok (world_ok hd hs ok small) dt v,
        dec_ok hs ok⟩) t
  rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (good z hz).1), advs_length] at few
  apply Nat.le_trans (Nat.mul_le_mul_left (2 ^ (k + 1)) few)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show k + 1 + (t + 1) = t + k + 2 by omega]
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (advice_budget hd s e (t + k) he ht) zs_count) (Nat.pow_pos (by omega))

end LinearMatroid.CutOrder

namespace LinearMatroid.CutOrder
open CutFamily CutFollow CutBound

private theorem transpose {X Y : Type} (xs : List X) (ys : List Y) (p : X → Y → Bool) :
    (xs.map fun x => (ys.filter (p x)).length).sum =
    (ys.map fun y => (xs.filter fun x => p x y).length).sum := by
  induction xs with
  | nil =>
    simp
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.sum_cons,← ih,Nat.zero_add]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.filter_cons] at ih; cases h : p x y <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
        Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

/-- Some input has small probability of a correct short transcript.
A list of seeds can include repetitions for rational probabilities. -/
theorem coin_tail {d s thr : Nat} (hd : 0 < d) (hs : 0 < s) (small : thr < 5 * m d s)
    (seeds : List Nat) (tr : Nat → List (List Nat) → List Bool)
    (g : Nat → List Bool → List (List Nat × List Nat))
    (e t k : Nat) (he : 576 * 2 ^ e ≤ d) (ht : t + k + 2 ≤ e * (L d * s * d / 2))
    (p : Nat → List (List Nat) → Bool)
    (good : ∀ i ∈ seeds, ∀ z ∈ zs d s, p i z = true → (tr i z).length ≤ t ∧
      CutTask.Valid (pub d s).r (pos d s z) thr (g i (tr i z)) (E d s) ∧ Det (g i (tr i z))) :
    ∃ z ∈ zs d s, 2 ^ (k + 1) * (seeds.filter fun i => p i z).length ≤ seeds.length := by
  have upper : 2 ^ (k + 1) * (seeds.map fun i => ((zs d s).filter (p i)).length).sum ≤
      seeds.length * (zs d s).length := by
    induction seeds with
    | nil => simp
    | cons i is ih =>
      have recu := ih (fun j hj => good j (by simp [hj]))
      have row := fast_success hd hs small (tr i) (g i) e t k he ht
        ((zs d s).filter (p i)) List.filter_sublist (by
          intro z hz
          obtain ⟨hz,hp⟩ := List.mem_filter.mp hz
          exact good i (by simp) z hz hp)
      rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul]
      omega
  rw [transpose seeds (zs d s) p] at upper
  have pos : 0 < (zs d s).length := by
    apply Classical.byContradiction
    intro h
    have l := Nat.lt_of_lt_of_le (Nat.pow_pos hd) (zs_count (d := d) (s := s))
    rw [show (zs d s).length = 0 by omega, Nat.mul_zero] at l
    omega
  apply Classical.byContradiction
  intro no
  have low (l : List (List (List Nat))) (sub : l ⊆ zs d s) :
      (seeds.length + 1) * l.length ≤
      2 ^ (k + 1) * (l.map fun z => (seeds.filter fun i => p i z).length).sum := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have a := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have b : ¬ 2 ^ (k + 1) * (seeds.filter fun i => p i z).length ≤ seeds.length :=
        fun h => no ⟨z,sub (by simp),h⟩
      rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  have bad := low (zs d s) (fun _ h => h)
  rw [Nat.succ_mul] at bad
  omega

end LinearMatroid.CutOrder
