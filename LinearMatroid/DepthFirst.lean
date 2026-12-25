import LinearMatroid.Freeze

/-! Averaging a binary series/parallel scan. All counts are integers
after clearing one common denominator. -/
namespace LinearMatroid.DepthFirst

/-- A node has remaining parallel depth h, signed path sum z, target
population d, benchmark count q, mean depth-first count x and fixed
rank excess g. At a parallel split a,b are left first and right second,
c,e are left second and right first. -/
inductive Plan (K : Int) : Int → Int → Int → Int → Int → Int → Prop
  | stop {h z d q x g : Int} (depth : 0 ≤ h) (size : 0 ≤ d)
      (hits : 0 ≤ x) (miss : g ≤ x) (cap : q ≤ d)
      (endpt : q ≤ x ∨ z = K ∨ z = -K) : Plan K h z d q x g
  | series {h z d f q r x y g j : Int} :
      Plan K h z d q x g → Plan K h z f r y j →
      Plan K h z (d+f) (q+r) (x+y) (g+j)
  | branch {h z d f q x g qa qb qc qe a b c e ga gb gc ge : Int} :
      Plan K h (z+1) d qa a ga → Plan K h (z-1) f qb b gb →
      Plan K h (z-1) d qc c gc → Plan K h (z+1) f qe e ge →
      -K < z → z < K → ga + gb = g → gc + ge = g → a+b+c+e = 2*x →
      2*q ≤ qa+qb+qc+qe + (ga-gc) →
      Plan K (h+1) z (d+f) q x g

theorem potential {K h z d q x g : Int} (p : Plan K h z d q x g)
    (pos : 0 < K) (lo : -K ≤ z) (hi : z ≤ K) :
    K*K*(2*q) ≤ K*K*(2*x + K*(2*x-g) - z*g) + 2*(z*z+h)*d := by
  induction p with
  | @stop h z d q x g depth size hits miss cap endpt =>
    have u := Int.mul_nonneg (show 0 ≤ K-z by omega) hits
    have v := Int.mul_nonneg (show 0 ≤ K+z by omega) (show 0 ≤ x-g by omega)
    have w : 0 ≤ K*(2*x-g)-z*g := by
      simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.two_mul,Int.mul_add] at u v ⊢
      omega
    have kk := Int.mul_nonneg (Int.le_of_lt pos) (Int.le_of_lt pos)
    have t := Int.mul_le_mul_of_nonneg_left
      (show 2*x ≤ 2*x + K*(2*x-g)-z*g by omega) kk
    have sq : 0 ≤ z*z := by
      by_cases t : 0 ≤ z
      · exact Int.mul_nonneg t t
      have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
      simpa [Int.neg_mul_neg] using this
    have a := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 2 by decide)
      (Int.add_nonneg sq depth)) size
    rcases endpt with e|e|e
    · have := Int.mul_le_mul_of_nonneg_left (show 2*q ≤ 2*x by omega) kk
      omega
    all_goals
      have zz : z*z = K*K := by simp [e,Int.neg_mul_neg]
      rw [zz]
      have i := Int.mul_le_mul_of_nonneg_left (show 2*q ≤ 2*d by omega) kk
      have j := Int.mul_nonneg depth size
      have k := Int.mul_nonneg kk hits
      simp only [Int.two_mul,Int.mul_add,Int.add_mul,Int.mul_assoc] at i j k t ⊢
      omega
  | series _ _ a b =>
    specialize a lo hi
    specialize b lo hi
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub] at a b ⊢
    omega
  | @branch h z d f q x g qa qb qc qe a b c e ga gb gc ge _ _ _ _ l u r s av w ia ib ic ie =>
    specialize ia (by omega) (by omega)
    specialize ib (by omega) (by omega)
    specialize ic (by omega) (by omega)
    specialize ie (by omega) (by omega)
    have kk := Int.mul_nonneg (Int.le_of_lt pos) (Int.le_of_lt pos)
    have t := Int.mul_le_mul_of_nonneg_left w kk
    have ax := congrArg (fun i => K*K*i) av
    have ay := congrArg (fun i => K*K*(K*i)) av
    have rx := congrArg (fun i => K*K*(K*i)) r
    have sx := congrArg (fun i => K*K*(K*i)) s
    have rz := congrArg (fun i => K*K*(z*i)) r
    have sz := congrArg (fun i => K*K*(z*i)) s
    have rr := congrArg (fun i => K*K*i) r
    have ss := congrArg (fun i => K*K*i) s
    simp only [Int.two_mul,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.one_mul,Int.mul_one] at ia ib ic ie t ax ay rx sx rz sz rr ss ⊢
    omega

theorem root {K h b x : Int} (p : Plan K h 0 b b x 0)
    (pos : 0 < K) (sz : 0 ≤ b) (k : 2*h ≤ K*K) :
    b ≤ 2*(1+K)*x := by
  have a := potential p pos (by omega) (by omega)
  have u := Int.mul_le_mul_of_nonneg_right k sz
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pos pos)
  simp only [Int.mul_zero,Int.zero_add,Int.sub_zero,
    Int.two_mul,Int.mul_add,Int.add_mul,Int.one_mul] at a u ⊢
  omega

open LocalOrder Freeze Classical
variable {α : Type}

/-- Stable promotion of one child preserves its winners. Any winner
in the child placed second had to win in the benchmark interleaving. -/
theorem split (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C L R D : Mask α) (apart : ∀ x, L x → ¬R x) :
    let t := fun A B => tally (fun x u => D x ∧ pick M A B x u) xs
    2*t C (join L R) + M.r C + M.r (join C (join L R)) ≤
      t C L + t (join C L) R + t (join C R) L + t C R +
      M.r (join C L) + M.r (join C R) := by
  let W := pick M C (join L R)
  let F := pick M C L
  let G := pick M C R
  let U := pick M (join C L) R
  let V := pick M (join C R) L
  let cnt := fun (P : α → List α → Prop) ys => tally (fun x t => D x ∧ P x t) ys
  have aux (ys : List α) :
      2*cnt W ys + tally U ys + tally V ys ≤
      cnt F ys + cnt U ys + cnt V ys + cnt G ys + tally W ys := by
    induction ys with
    | nil => simp [cnt,tally]
    | cons x t ih =>
      have w : W x t → F x t ∨ G x t := by
        intro p
        rcases p.1 with a|a
        · exact .inl ⟨a,Rank.smaller (fun _ h => h.imp_right (fun y => ⟨y.1,.inl y.2⟩)) p.2⟩
        exact .inr ⟨a,Rank.smaller (fun _ h => h.imp_right (fun y => ⟨y.1,.inr y.2⟩)) p.2⟩
      have u : U x t → W x t ∧ R x := by
        intro p
        refine ⟨⟨.inr p.1,Rank.smaller ?_ p.2⟩,p.1⟩
        rintro y (c|⟨m,l|r⟩)
        · exact .inl (.inl c)
        · exact .inl (.inr l)
        exact .inr ⟨m,r⟩
      have v : V x t → W x t ∧ L x := by
        intro p
        refine ⟨⟨.inl p.1,Rank.smaller ?_ p.2⟩,p.1⟩
        rintro y (c|⟨m,l|r⟩)
        · exact .inl (.inl c)
        · exact .inr ⟨m,l⟩
        exact .inl (.inr r)
      have := apart x
      simp only [cnt,tally] at ih ⊢
      grind
  have eq (A B : Mask α) : M.r A + tally (pick M A B) xs = M.r (join A B) := by
    simpa only [show pool A B xs = join A B by funext x; simp [pool,seen,full,join]]
      using total M A B xs
  have u := eq (join C L) R
  have v := eq (join C R) L
  have w := eq C (join L R)
  rw [show join (join C L) R = join C (join L R) by funext x; simp [join,or_assoc]] at u
  rw [show join (join C R) L = join C (join L R) by funext x; simp only [join]; grind] at v
  have a := aux xs
  unfold cnt W F G U V at a
  dsimp
  omega
end LinearMatroid.DepthFirst
