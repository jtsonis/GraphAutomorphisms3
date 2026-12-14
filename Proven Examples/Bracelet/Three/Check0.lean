import «Proven Examples».Bracelet.Three

/-!
# The 3-bracelet: kernel checks, part 1 of 4

Segments of the exhaustive check of `Bracelet/Three.lean`, each a separate declaration so that the
kernel's working memory stays small (`seg_abc_j` is segment `j` for the vertex map
`0 ↦ a, 1 ↦ b, 2 ↦ c`). They are reassembled in `Three/Lower.lean`.

The four parts import each other in a chain so that they build one after another: a single
segment can take about 4 GB of kernel memory on top of the imports, and four at once may not fit.
-/

namespace Bracelet

set_option maxHeartbeats 0 in
theorem seg_002_0 :
    ((((pairs (phiOf 0 0 2)).drop 0).take 216).all (checkPair (phiOf 0 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_3 :
    ((((pairs (phiOf 0 1 2)).drop 5).take 28).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_4 :
    ((((pairs (phiOf 0 1 2)).drop 33).take 23).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_6 :
    ((((pairs (phiOf 0 1 2)).drop 57).take 1).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_012_12 :
    ((((pairs (phiOf 0 1 2)).drop 161).take 39).all (checkPair (phiOf 0 1 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_2 :
    ((((pairs (phiOf 0 2 1)).drop 2).take 3).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_3 :
    ((((pairs (phiOf 0 2 1)).drop 5).take 25).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_6 :
    ((((pairs (phiOf 0 2 1)).drop 57).take 1).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_9 :
    ((((pairs (phiOf 0 2 1)).drop 97).take 31).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_021_11 :
    ((((pairs (phiOf 0 2 1)).drop 145).take 16).all (checkPair (phiOf 0 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_4 :
    ((((pairs (phiOf 1 0 2)).drop 34).take 22).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_6 :
    ((((pairs (phiOf 1 0 2)).drop 57).take 1).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_102_8 :
    ((((pairs (phiOf 1 0 2)).drop 61).take 40).all (checkPair (phiOf 1 0 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_6 :
    ((((pairs (phiOf 1 2 0)).drop 57).take 1).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_7 :
    ((((pairs (phiOf 1 2 0)).drop 58).take 3).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_120_10 :
    ((((pairs (phiOf 1 2 0)).drop 128).take 17).all (checkPair (phiOf 1 2 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_121_0 :
    ((((pairs (phiOf 1 2 1)).drop 0).take 316).all (checkPair (phiOf 1 2 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_122_0 :
    ((((pairs (phiOf 1 2 2)).drop 0).take 216).all (checkPair (phiOf 1 2 2))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_6 :
    ((((pairs (phiOf 2 0 1)).drop 57).take 1).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_13 :
    ((((pairs (phiOf 2 0 1)).drop 198).take 64).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_201_14 :
    ((((pairs (phiOf 2 0 1)).drop 262).take 54).all (checkPair (phiOf 2 0 1))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_2 :
    ((((pairs (phiOf 2 1 0)).drop 2).take 3).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_6 :
    ((((pairs (phiOf 2 1 0)).drop 57).take 1).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_7 :
    ((((pairs (phiOf 2 1 0)).drop 58).take 3).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_12 :
    ((((pairs (phiOf 2 1 0)).drop 161).take 39).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_210_13 :
    ((((pairs (phiOf 2 1 0)).drop 200).take 54).all (checkPair (phiOf 2 1 0))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem seg_221_0 :
    ((((pairs (phiOf 2 2 1)).drop 0).take 216).all (checkPair (phiOf 2 2 1))) = true := by
  decide +kernel

end Bracelet
