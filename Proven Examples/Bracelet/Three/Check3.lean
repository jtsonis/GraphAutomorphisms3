import «Proven Examples».Bracelet.Three.Check2

/-!
# The 3-bracelet: kernel checks, part 4 of 4

Segments of the exhaustive check of `Bracelet/Three.lean`, each a separate declaration so that the
kernel's working memory stays small (`seg_abc_j` is segment `j` for the vertex map
`0 ↦ a, 1 ↦ b, 2 ↦ c`). They are reassembled in `Three/Lower.lean`.

The four parts import each other in a chain so that they build one after another: a single
segment can take about 4 GB of kernel memory on top of the imports, and four at once may not fit.
-/

namespace Bracelet

set_option maxHeartbeats 0 in
theorem seg_000_0 :
    ((((pairs (phiOf 0 0 0)).drop 0).take 144).all (checkPair (phiOf 0 0 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_001_0 :
    ((((pairs (phiOf 0 0 1)).drop 0).take 216).all (checkPair (phiOf 0 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_0 :
    ((((pairs (phiOf 0 1 2)).drop 0).take 1).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_2 :
    ((((pairs (phiOf 0 1 2)).drop 2).take 3).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_11 :
    ((((pairs (phiOf 0 1 2)).drop 145).take 16).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_0 :
    ((((pairs (phiOf 0 2 1)).drop 0).take 1).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_12 :
    ((((pairs (phiOf 0 2 1)).drop 161).take 37).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_14 :
    ((((pairs (phiOf 0 2 1)).drop 262).take 54).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_100_0 :
    ((((pairs (phiOf 1 0 0)).drop 0).take 216).all (checkPair (phiOf 1 0 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_101_0 :
    ((((pairs (phiOf 1 0 1)).drop 0).take 316).all (checkPair (phiOf 1 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_0 :
    ((((pairs (phiOf 1 0 2)).drop 0).take 1).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_7 :
    ((((pairs (phiOf 1 0 2)).drop 58).take 3).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_10 :
    ((((pairs (phiOf 1 0 2)).drop 128).take 17).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_12 :
    ((((pairs (phiOf 1 0 2)).drop 161).take 39).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_111_0 :
    ((((pairs (phiOf 1 1 1)).drop 0).take 144).all (checkPair (phiOf 1 1 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_0 :
    ((((pairs (phiOf 1 2 0)).drop 0).take 1).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_4 :
    ((((pairs (phiOf 1 2 0)).drop 34).take 22).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_8 :
    ((((pairs (phiOf 1 2 0)).drop 61).take 40).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_9 :
    ((((pairs (phiOf 1 2 0)).drop 101).take 27).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_12 :
    ((((pairs (phiOf 1 2 0)).drop 161).take 39).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_0 :
    ((((pairs (phiOf 2 0 1)).drop 0).take 1).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_2 :
    ((((pairs (phiOf 2 0 1)).drop 2).take 3).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_3 :
    ((((pairs (phiOf 2 0 1)).drop 5).take 24).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_4 :
    ((((pairs (phiOf 2 0 1)).drop 29).take 27).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_7 :
    ((((pairs (phiOf 2 0 1)).drop 58).take 3).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_12 :
    ((((pairs (phiOf 2 0 1)).drop 161).take 37).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_0 :
    ((((pairs (phiOf 2 1 0)).drop 0).take 1).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_3 :
    ((((pairs (phiOf 2 1 0)).drop 5).take 24).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_220_0 :
    ((((pairs (phiOf 2 2 0)).drop 0).take 216).all (checkPair (phiOf 2 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_222_0 :
    ((((pairs (phiOf 2 2 2)).drop 0).take 144).all (checkPair (phiOf 2 2 2))) = true := by
  decide +kernel

end Bracelet
