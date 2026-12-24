import Std

/-! Four masks on the weight-two layer. The ten low-to-high bits are
A b B c C d D e E f. Lowercase blocks are the additional directions
available in both their cell and the span of earlier cells. -/
namespace LinearMatroid.FourMasks

theorem certificate (r : Nat → Nat)
    (sub : ∀ i j, r (i ||| j) + r (i &&& j) ≤ r i + r j)
    (span3 : r 3 ≤ r 1)
    (span15 : r 15 ≤ r 7)
    (span63 : r 63 ≤ r 31)
    (span255 : r 255 ≤ r 127)
    (span1023 : r 1023 ≤ r 511)
    : 2 * r 1023 + r 682 ≤ r 31 + r 481 + r 614 + r 920  := by
  -- Abd and bBd
  have h3 : r 39 + r 34 ≤ r 35 + r 38 := sub 35 38
  -- Ab and Ad
  have h5 : r 35 + r 1 ≤ r 3 + r 33 := sub 3 33
  -- AbBc and AbBd
  have h6 : r 47 + r 7 ≤ r 15 + r 39 := sub 15 39
  -- AbcdDe and AbcdDf
  have h9 : r 747 + r 107 ≤ r 235 + r 619 := sub 235 619
  -- AbBcCdDe and AbcdDeE
  have h12 : r 511 + r 235 ≤ r 255 + r 491 := sub 255 491
  -- bd and cef
  have h13 : r 682 + r 0 ≤ r 34 + r 648 := sub 34 648
  -- AbcdDef and cCeEf
  have h14 : r 1019 + r 648 ≤ r 747 + r 920 := sub 747 920
  -- AbBcd and bBdDf
  have h15 : r 623 + r 38 ≤ r 47 + r 614 := sub 47 614
  -- AbBcCd and AdD
  have h16 : r 127 + r 33 ≤ r 63 + r 97 := sub 63 97
  -- AbcdD and AdDeE
  have h17 : r 491 + r 97 ≤ r 107 + r 481 := sub 107 481
  -- AbBcdDf and AbcCdDeEf
  have h18 : r 1023 + r 619 ≤ r 623 + r 1019 := sub 623 1019
  omega

end LinearMatroid.FourMasks
