import «Proven Examples».Bracelet.Three.Check0

/-!
# The 3-bracelet: kernel checks, part 2 of 4

Segments of the exhaustive check of `Bracelet/Three.lean`, each a separate declaration so that the
kernel's working memory stays small (`seg_abc_j` is segment `j` for the vertex map
`0 ↦ a, 1 ↦ b, 2 ↦ c`). They are reassembled in `Three/Lower.lean`.

The four parts import each other in a chain so that they build one after another: a single
segment can take about 4 GB of kernel memory on top of the imports, and four at once may not fit.
-/

namespace Bracelet

set_option maxHeartbeats 0 in
theorem seg_010_0 :
    ((((pairs (phiOf 0 1 0)).drop 0).take 316).all (checkPair (phiOf 0 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_011_0 :
    ((((pairs (phiOf 0 1 1)).drop 0).take 216).all (checkPair (phiOf 0 1 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_5 :
    ((((pairs (phiOf 0 1 2)).drop 56).take 1).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_4 :
    ((((pairs (phiOf 0 2 1)).drop 30).take 26).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_5 :
    ((((pairs (phiOf 0 2 1)).drop 56).take 1).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_7 :
    ((((pairs (phiOf 0 2 1)).drop 58).take 3).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_8 :
    ((((pairs (phiOf 0 2 1)).drop 61).take 36).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_10 :
    ((((pairs (phiOf 0 2 1)).drop 128).take 17).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_13 :
    ((((pairs (phiOf 0 2 1)).drop 198).take 64).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_5 :
    ((((pairs (phiOf 1 0 2)).drop 56).take 1).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_9 :
    ((((pairs (phiOf 1 0 2)).drop 101).take 27).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_13 :
    ((((pairs (phiOf 1 0 2)).drop 200).take 54).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_14 :
    ((((pairs (phiOf 1 0 2)).drop 254).take 62).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_110_0 :
    ((((pairs (phiOf 1 1 0)).drop 0).take 216).all (checkPair (phiOf 1 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_2 :
    ((((pairs (phiOf 1 2 0)).drop 2).take 3).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_3 :
    ((((pairs (phiOf 1 2 0)).drop 5).take 29).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_5 :
    ((((pairs (phiOf 1 2 0)).drop 56).take 1).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_11 :
    ((((pairs (phiOf 1 2 0)).drop 145).take 16).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_200_0 :
    ((((pairs (phiOf 2 0 0)).drop 0).take 216).all (checkPair (phiOf 2 0 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_5 :
    ((((pairs (phiOf 2 0 1)).drop 56).take 1).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_202_0 :
    ((((pairs (phiOf 2 0 2)).drop 0).take 316).all (checkPair (phiOf 2 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_5 :
    ((((pairs (phiOf 2 1 0)).drop 56).take 1).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_8 :
    ((((pairs (phiOf 2 1 0)).drop 61).take 35).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_9 :
    ((((pairs (phiOf 2 1 0)).drop 96).take 32).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_10 :
    ((((pairs (phiOf 2 1 0)).drop 128).take 17).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_11 :
    ((((pairs (phiOf 2 1 0)).drop 145).take 16).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_14 :
    ((((pairs (phiOf 2 1 0)).drop 254).take 62).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

end Bracelet
