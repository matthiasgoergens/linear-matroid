import Std

/-!
Size accounting for the two recursive calls in block-compressed heap
evaluation. All positions here are 1-based, from heaviest to lightest.
A group with offset a has representatives a+1, a+5, ... . For the
discarded group D take a = 0. For the survivor group F take a = |F| mod 4,
so counting from the light end these are exactly positions 4, 8, ... .
The correctness of the lifted membership decisions is a separate issue.
-/
namespace LinearMatroid.Shy

/-- Number of representatives in the heaviest p positions at fixed offset a. -/
def packets (a p : Nat) := (p + 3 - a) / 4

theorem packet_iff (a p j : Nat) :
    j < packets a p ↔ a + 1 + 4*j ≤ p := by
  unfold packets
  omega

theorem packet_counts (d f : Nat) :
    packets 0 d = (d+3)/4 ∧ packets (f%4) f = f/4 ∧
    4*(packets 0 d + packets (f%4) f) ≤ d+f+3 := by
  unfold packets
  omega

/-- If z chosen representatives lie in the heaviest p positions
(the prefix ending at the lightest chosen one, or empty), lifting that
prefix certifies at least 4z−3 items. No contiguity assumption on the
chosen representatives is needed. -/
theorem lift_count {a p z : Nat} (h : z ≤ packets a p) :
    4*z ≤ p + 3 := by
  unfold packets at h
  omega

/-- Cardinalities for one original block. The lifted prefixes of D and F
contain all representatives of that group chosen by the compressed solve. -/
structure Block where
  d : Nat
  f : Nat
  liftD : Nat
  liftF : Nat
  chosenD : Nat
  chosenF : Nat
  fitsD : liftD ≤ d
  fitsF : liftF ≤ f
  coverD : chosenD ≤ packets 0 liftD
  coverF : chosenF ≤ packets (f%4) liftF

def Block.original (b : Block) := b.d + b.f
def Block.compressed (b : Block) := packets 0 b.d + packets (b.f%4) b.f
def Block.grows (b : Block) := packets (b.f%4) b.f
def Block.chosen (b : Block) := b.chosenD + b.chosenF
def Block.lifted (b : Block) := b.liftD + b.liftF

/-- Across blocks, counts of selected representatives can move between
groups. The bound uses the sum rather than a local rank assumption. -/
theorem block_totals (bs : List Block) :
    4 * (bs.map Block.compressed).sum ≤ (bs.map Block.original).sum + 3 * bs.length ∧
    (bs.map Block.f).sum ≤ 4 * (bs.map Block.grows).sum + 3 * bs.length ∧
    4 * (bs.map Block.chosen).sum ≤ (bs.map Block.lifted).sum + 6 * bs.length ∧
    (bs.map Block.lifted).sum ≤ (bs.map Block.original).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨_,hf,hc⟩ := packet_counts b.d b.f
    have hd := lift_count b.coverD
    have he := lift_count b.coverF
    have := b.fitsD
    have := b.fitsF
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    simp only [Block.compressed, Block.original, Block.grows, Block.chosen, Block.lifted] at *
    omega

/-- The compressed solution selects exactly as many representatives as
there are grow operations, regardless of which group they came from. -/
theorem size_bounds (bs : List Block)
    (rank : (bs.map Block.chosen).sum = (bs.map Block.grows).sum) :
    (bs.map Block.compressed).sum ≤ (bs.map Block.original).sum / 4 + bs.length ∧
    (bs.map Block.f).sum ≤ (bs.map Block.lifted).sum + 9 * bs.length := by
  have := block_totals bs
  omega

theorem geometric_bound {n r m lifted blocks : Nat}
    (large : 256 < n) (high : n ≤ 2*r) (count : blocks = (n+255)/256)
    (short : m ≤ n/4 + blocks) (many : r ≤ lifted + 9*blocks) :
    8 * (m + (n - lifted)) ≤ 7*n := by
  omega

theorem pass_bound (bs : List Block)
    (rank : (bs.map Block.chosen).sum = (bs.map Block.grows).sum)
    (large : 256 < (bs.map Block.original).sum)
    (high : (bs.map Block.original).sum ≤ 2 * (bs.map Block.f).sum)
    (count : bs.length = ((bs.map Block.original).sum + 255)/256) :
    8 * ((bs.map Block.compressed).sum +
      ((bs.map Block.original).sum - (bs.map Block.lifted).sum)) ≤
        7 * (bs.map Block.original).sum := by
  obtain ⟨short,many⟩ := size_bounds bs rank
  exact geometric_bound large high count short many

/-- Indices are the input length and total length over all recursive calls.
An order reversal is part of the same call. -/
inductive SizeTree : Nat → Nat → Prop where
  | leaf (n) : SizeTree n n
  | fork {n m k u v} : 8*(m+k) ≤ 7*n →
      SizeTree m u → SizeTree k v → SizeTree n (n+u+v)

theorem total_size {n total : Nat} (h : SizeTree n total) : total ≤ 8*n := by
  induction h <;> omega

end LinearMatroid.Shy
