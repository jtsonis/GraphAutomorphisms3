import «Proven Examples».Bracelet.Three.Check1

/-!
# The 3-bracelet: kernel checks, part 3 of 4

Segments of the exhaustive check of `Bracelet/Three.lean`, each a separate declaration so that the
kernel's working memory stays small (`seg_abc_j` is segment `j` for the vertex map
`0 ↦ a, 1 ↦ b, 2 ↦ c`). They are reassembled in `Three/Lower.lean`.

The four parts import each other in a chain so that they build one after another: a single
segment can take about 4 GB of kernel memory on top of the imports, and four at once may not fit.
-/

namespace Bracelet

set_option maxHeartbeats 0 in
theorem seg_012_1 :
    ((((pairs (phiOf 0 1 2)).drop 1).take 1).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_7 :
    ((((pairs (phiOf 0 1 2)).drop 58).take 3).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_8 :
    ((((pairs (phiOf 0 1 2)).drop 61).take 40).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_9 :
    ((((pairs (phiOf 0 1 2)).drop 101).take 27).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_10 :
    ((((pairs (phiOf 0 1 2)).drop 128).take 17).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_13 :
    ((((pairs (phiOf 0 1 2)).drop 200).take 54).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_14 :
    ((((pairs (phiOf 0 1 2)).drop 254).take 62).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_020_0 :
    ((((pairs (phiOf 0 2 0)).drop 0).take 316).all (checkPair (phiOf 0 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_1 :
    ((((pairs (phiOf 0 2 1)).drop 1).take 1).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_022_0 :
    ((((pairs (phiOf 0 2 2)).drop 0).take 216).all (checkPair (phiOf 0 2 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_1 :
    ((((pairs (phiOf 1 0 2)).drop 1).take 1).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_2 :
    ((((pairs (phiOf 1 0 2)).drop 2).take 3).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_3 :
    ((((pairs (phiOf 1 0 2)).drop 5).take 29).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_11 :
    ((((pairs (phiOf 1 0 2)).drop 145).take 16).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_112_0 :
    ((((pairs (phiOf 1 1 2)).drop 0).take 216).all (checkPair (phiOf 1 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_1 :
    ((((pairs (phiOf 1 2 0)).drop 1).take 1).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_13 :
    ((((pairs (phiOf 1 2 0)).drop 200).take 60).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_14 :
    ((((pairs (phiOf 1 2 0)).drop 260).take 56).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_1 :
    ((((pairs (phiOf 2 0 1)).drop 1).take 1).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_8 :
    ((((pairs (phiOf 2 0 1)).drop 61).take 35).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_9 :
    ((((pairs (phiOf 2 0 1)).drop 96).take 32).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_10 :
    ((((pairs (phiOf 2 0 1)).drop 128).take 17).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_11 :
    ((((pairs (phiOf 2 0 1)).drop 145).take 16).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_1 :
    ((((pairs (phiOf 2 1 0)).drop 1).take 1).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_4 :
    ((((pairs (phiOf 2 1 0)).drop 29).take 27).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_211_0 :
    ((((pairs (phiOf 2 1 1)).drop 0).take 216).all (checkPair (phiOf 2 1 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_212_0 :
    ((((pairs (phiOf 2 1 2)).drop 0).take 316).all (checkPair (phiOf 2 1 2))) = true := by
  decide +kernel

end Bracelet
