import Std

namespace LinearMatroid.LaminarPackets

/-- Child counts add at a meld. -/
theorem merge {a b x y : Nat} (u : 12*x ≤ a) (v : 12*y ≤ b) :
    12*(x+y) ≤ a+b := by omega

theorem merge_rev {a b x y : Nat} (u : a ≤ 12*x) (v : b ≤ 12*y) :
    a+b ≤ 12*(x+y) := by omega

theorem winners {q p : Nat} (h : 12*p ≤ q) (k : Nat) :
    12*(p - (k+11)/12) ≤ q-k := by omega

theorem losers {q p : Nat} (h : q ≤ 12*p) (k : Nat) :
    q-k ≤ 12*(p - k/12) := by omega

theorem no_underflow {q p k : Nat} (h : q ≤ 12*p) (ok : k ≤ q) :
    k/12 ≤ p := by omega

theorem aux {x m l : Nat} (size : x = 16*m+l) (rem : l < 16) :
    48*((4*m+l+11)/12) ≤ x+96 := by omega

theorem high_progress {n h m d z : Nat} (few : 2048*h ≤ n)
    (packets : n ≤ 16*m+15*h) (dense : 2*d ≤ n)
    (wins : 12*m ≤ 12*z+d+11*h) :
    96*m + n ≤ 96*(5*z) := by omega

theorem low_progress {n h m u d z : Nat} (few : 2048*h ≤ n)
    (packets : 16*m ≤ n) (extra : 48*u ≤ n+96*h) (sparse : n ≤ 2*d)
    (losses : d ≤ 12*(z+u)+11*h) :
    96*(m+u) + n ≤ 96*(5*z) := by omega

end LinearMatroid.LaminarPackets
