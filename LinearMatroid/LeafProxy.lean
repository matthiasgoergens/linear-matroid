import LinearMatroid.RankPath

/-! Compare actual and proxy greedy on whole leaves. The proxy may
have a different rank and its reference rows need not be independent. -/
namespace LinearMatroid.LeafProxy
open Classical LocalOrder
noncomputable section
variable {α : Type}

def below (Q N : Rank α) :=
  ∀ (x : α) (S : Mask α), Q.r S < Q.r (add x S) → N.r S < N.r (add x S)

def win (N : Rank α) (C : Mask α) := pick N C allItems

theorem preserve {Q N : Rank α} (h : below Q N) (C : Mask α) (x : α) (t : List α)
    (w : win Q C x t) : win N C x t := ⟨w.1,h x _ w.2⟩

theorem leaf (M N Q : Rank α) (m : below Q M) (n : below Q N)
    (C : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => win N C x t ∧ ¬ win M C x t) xs + Q.r allItems + N.r C ≤
      N.r allItems + Q.r C := by
  have l := RankPath.count N xs full (show Sub C allItems from fun _ _ => trivial)
  have r := RankPath.count Q xs full (show Sub C allItems from fun _ _ => trivial)
  have aux (ys : List α) :
      tally (fun x t => win N C x t ∧ ¬ win M C x t) ys + tally (win Q C) ys ≤
        tally (win N C) ys := by
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have := preserve m C x t
      have := preserve n C x t
      simp only [tally]
      grind
  have := aux xs
  unfold win at *
  omega

def freeze (B L : Mask α) : Mask α := fun x => B x ∧ ¬ L x

def hit (M : Rank α) (B : Mask α) (ls : List (Mask α)) (x : α) (t : List α) :=
  ∃ L ∈ ls, win M (freeze B L) x t

def short (N : Rank α) (B : Mask α) (h : Nat) (x : α) (t : List α) :=
  ∃ J : List α, J.length ≤ h ∧ (∀ i ∈ J, B i) ∧ win N (freeze B (fun i => i ∈ J)) x t

theorem transfer (M N Q : Rank α) (m : below Q M) (n : below Q N)
    (B : Mask α) (ls : List (Mask α)) (xs : List α) (full : ∀ x, x ∈ xs)
    (h d : Nat) (loss : N.r allItems ≤ Q.r allItems + d)
    (covers : ∀ J : List α, J.length ≤ h → (∀ i ∈ J, B i) →
      ∃ L ∈ ls, ∀ i ∈ J, L i) :
    tally (fun x t => short N B h x t ∧ ¬ hit M B ls x t) xs ≤ ls.length * d := by
  let bad (L : Mask α) (x : α) (t : List α) :=
    win N (freeze B L) x t ∧ ¬ win M (freeze B L) x t
  have single (L : Mask α) : tally (bad L) xs ≤ d := by
    have a := leaf M N Q m n (freeze B L) xs full
    have c : Q.r (freeze B L) ≤ N.r (freeze B L) := by
      have aux (ys : List α) : tally (takeItem Q (freeze B L)) ys ≤
          tally (takeItem N (freeze B L)) ys := by
        induction ys with
        | nil => simp [tally]
        | cons x t ih =>
          have imp : takeItem Q (freeze B L) x t → takeItem N (freeze B L) x t :=
            fun p => ⟨p.1,n x _ p.2⟩
          simp only [tally]; grind
      have eq : seen (freeze B L) xs = freeze B L := by funext x; simp [seen,full]
      have p := aux xs
      rw [greedy_rank,greedy_rank,eq] at p
      exact p
    unfold bad
    omega
  have sum (us : List (Mask α)) :
      tally (fun x t => ∃ L ∈ us, bad L x t) xs ≤ us.length * d := by
    induction us with
    | nil => simp [show ∀ ys : List α, tally (fun _ _ => False) ys = 0 by
                      intro ys; induction ys <;> simp_all [tally]]
    | cons L us ih =>
      have a (ys : List α) :
          tally (fun x t => ∃ D ∈ L :: us, bad D x t) ys ≤
            tally (bad L) ys + tally (fun x t => ∃ D ∈ us, bad D x t) ys := by
        induction ys with
        | nil => simp [tally]
        | cons x t prev =>
          simp only [tally,List.mem_cons, or_and_right,exists_or,exists_eq_left]
          grind
      have := single L
      have := a xs
      rw [List.length_cons,Nat.add_mul]
      omega
  apply Nat.le_trans _ (sum ls)
  have imp (x : α) (t : List α) (v : short N B h x t ∧ ¬ hit M B ls x t) :
      ∃ L ∈ ls, bad L x t := by
    obtain ⟨⟨J,len,rows,w⟩,miss⟩ := v
    obtain ⟨L,l,inc⟩ := covers J len rows
    exact ⟨L,l,RankPath.persist N (fun y p => ⟨p.1,fun a => p.2 (inc y a)⟩)
      allItems x t w,fun p => miss ⟨L,l,p⟩⟩
  clear full single sum
  induction xs with
  | nil => simp [tally]
  | cons x t ih => have := imp x t; simp only [tally]; grind

end
end LinearMatroid.LeafProxy
