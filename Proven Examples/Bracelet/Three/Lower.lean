import «Proven Examples».Bracelet.Three.Check0
import «Proven Examples».Bracelet.Three.Check1
import «Proven Examples».Bracelet.Three.Check2
import «Proven Examples».Bracelet.Three.Check3

open Matrix TrainTrack

/-!
# The 3-bracelet: the lower bound

Combines the kernel checks (`Three/Check0.lean` … `Three/Check3.lean`) with the certificates of
`Bracelet/Three.lean` and Ham–Song (`bracelet3_lower`).
-/

namespace Bracelet

theorem checkPhi_000 : checkPhi (phiOf 0 0 0) = true := by
  have h : ((pairs (phiOf 0 0 0)).drop 0).all (checkPair (phiOf 0 0 0)) = true :=
    all_seg _ _ 0 144 seg_000_0
      (all_end _ _ 144 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_001 : checkPhi (phiOf 0 0 1) = true := by
  have h : ((pairs (phiOf 0 0 1)).drop 0).all (checkPair (phiOf 0 0 1)) = true :=
    all_seg _ _ 0 216 seg_001_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_002 : checkPhi (phiOf 0 0 2) = true := by
  have h : ((pairs (phiOf 0 0 2)).drop 0).all (checkPair (phiOf 0 0 2)) = true :=
    all_seg _ _ 0 216 seg_002_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_010 : checkPhi (phiOf 0 1 0) = true := by
  have h : ((pairs (phiOf 0 1 0)).drop 0).all (checkPair (phiOf 0 1 0)) = true :=
    all_seg _ _ 0 316 seg_010_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_011 : checkPhi (phiOf 0 1 1) = true := by
  have h : ((pairs (phiOf 0 1 1)).drop 0).all (checkPair (phiOf 0 1 1)) = true :=
    all_seg _ _ 0 216 seg_011_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_012 : checkPhi (phiOf 0 1 2) = true := by
  have h : ((pairs (phiOf 0 1 2)).drop 0).all (checkPair (phiOf 0 1 2)) = true :=
    all_seg _ _ 0 1 seg_012_0
      (all_seg _ _ 1 1 seg_012_1
      (all_seg _ _ 2 3 seg_012_2
      (all_seg _ _ 5 28 seg_012_3
      (all_seg _ _ 33 23 seg_012_4
      (all_seg _ _ 56 1 seg_012_5
      (all_seg _ _ 57 1 seg_012_6
      (all_seg _ _ 58 3 seg_012_7
      (all_seg _ _ 61 40 seg_012_8
      (all_seg _ _ 101 27 seg_012_9
      (all_seg _ _ 128 17 seg_012_10
      (all_seg _ _ 145 16 seg_012_11
      (all_seg _ _ 161 39 seg_012_12
      (all_seg _ _ 200 54 seg_012_13
      (all_seg _ _ 254 62 seg_012_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_020 : checkPhi (phiOf 0 2 0) = true := by
  have h : ((pairs (phiOf 0 2 0)).drop 0).all (checkPair (phiOf 0 2 0)) = true :=
    all_seg _ _ 0 316 seg_020_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_021 : checkPhi (phiOf 0 2 1) = true := by
  have h : ((pairs (phiOf 0 2 1)).drop 0).all (checkPair (phiOf 0 2 1)) = true :=
    all_seg _ _ 0 1 seg_021_0
      (all_seg _ _ 1 1 seg_021_1
      (all_seg _ _ 2 3 seg_021_2
      (all_seg _ _ 5 25 seg_021_3
      (all_seg _ _ 30 26 seg_021_4
      (all_seg _ _ 56 1 seg_021_5
      (all_seg _ _ 57 1 seg_021_6
      (all_seg _ _ 58 3 seg_021_7
      (all_seg _ _ 61 36 seg_021_8
      (all_seg _ _ 97 31 seg_021_9
      (all_seg _ _ 128 17 seg_021_10
      (all_seg _ _ 145 16 seg_021_11
      (all_seg _ _ 161 37 seg_021_12
      (all_seg _ _ 198 64 seg_021_13
      (all_seg _ _ 262 54 seg_021_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_022 : checkPhi (phiOf 0 2 2) = true := by
  have h : ((pairs (phiOf 0 2 2)).drop 0).all (checkPair (phiOf 0 2 2)) = true :=
    all_seg _ _ 0 216 seg_022_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_100 : checkPhi (phiOf 1 0 0) = true := by
  have h : ((pairs (phiOf 1 0 0)).drop 0).all (checkPair (phiOf 1 0 0)) = true :=
    all_seg _ _ 0 216 seg_100_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_101 : checkPhi (phiOf 1 0 1) = true := by
  have h : ((pairs (phiOf 1 0 1)).drop 0).all (checkPair (phiOf 1 0 1)) = true :=
    all_seg _ _ 0 316 seg_101_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_102 : checkPhi (phiOf 1 0 2) = true := by
  have h : ((pairs (phiOf 1 0 2)).drop 0).all (checkPair (phiOf 1 0 2)) = true :=
    all_seg _ _ 0 1 seg_102_0
      (all_seg _ _ 1 1 seg_102_1
      (all_seg _ _ 2 3 seg_102_2
      (all_seg _ _ 5 29 seg_102_3
      (all_seg _ _ 34 22 seg_102_4
      (all_seg _ _ 56 1 seg_102_5
      (all_seg _ _ 57 1 seg_102_6
      (all_seg _ _ 58 3 seg_102_7
      (all_seg _ _ 61 40 seg_102_8
      (all_seg _ _ 101 27 seg_102_9
      (all_seg _ _ 128 17 seg_102_10
      (all_seg _ _ 145 16 seg_102_11
      (all_seg _ _ 161 39 seg_102_12
      (all_seg _ _ 200 54 seg_102_13
      (all_seg _ _ 254 62 seg_102_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_110 : checkPhi (phiOf 1 1 0) = true := by
  have h : ((pairs (phiOf 1 1 0)).drop 0).all (checkPair (phiOf 1 1 0)) = true :=
    all_seg _ _ 0 216 seg_110_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_111 : checkPhi (phiOf 1 1 1) = true := by
  have h : ((pairs (phiOf 1 1 1)).drop 0).all (checkPair (phiOf 1 1 1)) = true :=
    all_seg _ _ 0 144 seg_111_0
      (all_end _ _ 144 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_112 : checkPhi (phiOf 1 1 2) = true := by
  have h : ((pairs (phiOf 1 1 2)).drop 0).all (checkPair (phiOf 1 1 2)) = true :=
    all_seg _ _ 0 216 seg_112_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_120 : checkPhi (phiOf 1 2 0) = true := by
  have h : ((pairs (phiOf 1 2 0)).drop 0).all (checkPair (phiOf 1 2 0)) = true :=
    all_seg _ _ 0 1 seg_120_0
      (all_seg _ _ 1 1 seg_120_1
      (all_seg _ _ 2 3 seg_120_2
      (all_seg _ _ 5 29 seg_120_3
      (all_seg _ _ 34 22 seg_120_4
      (all_seg _ _ 56 1 seg_120_5
      (all_seg _ _ 57 1 seg_120_6
      (all_seg _ _ 58 3 seg_120_7
      (all_seg _ _ 61 40 seg_120_8
      (all_seg _ _ 101 27 seg_120_9
      (all_seg _ _ 128 17 seg_120_10
      (all_seg _ _ 145 16 seg_120_11
      (all_seg _ _ 161 39 seg_120_12
      (all_seg _ _ 200 60 seg_120_13
      (all_seg _ _ 260 56 seg_120_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_121 : checkPhi (phiOf 1 2 1) = true := by
  have h : ((pairs (phiOf 1 2 1)).drop 0).all (checkPair (phiOf 1 2 1)) = true :=
    all_seg _ _ 0 316 seg_121_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_122 : checkPhi (phiOf 1 2 2) = true := by
  have h : ((pairs (phiOf 1 2 2)).drop 0).all (checkPair (phiOf 1 2 2)) = true :=
    all_seg _ _ 0 216 seg_122_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_200 : checkPhi (phiOf 2 0 0) = true := by
  have h : ((pairs (phiOf 2 0 0)).drop 0).all (checkPair (phiOf 2 0 0)) = true :=
    all_seg _ _ 0 216 seg_200_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_201 : checkPhi (phiOf 2 0 1) = true := by
  have h : ((pairs (phiOf 2 0 1)).drop 0).all (checkPair (phiOf 2 0 1)) = true :=
    all_seg _ _ 0 1 seg_201_0
      (all_seg _ _ 1 1 seg_201_1
      (all_seg _ _ 2 3 seg_201_2
      (all_seg _ _ 5 24 seg_201_3
      (all_seg _ _ 29 27 seg_201_4
      (all_seg _ _ 56 1 seg_201_5
      (all_seg _ _ 57 1 seg_201_6
      (all_seg _ _ 58 3 seg_201_7
      (all_seg _ _ 61 35 seg_201_8
      (all_seg _ _ 96 32 seg_201_9
      (all_seg _ _ 128 17 seg_201_10
      (all_seg _ _ 145 16 seg_201_11
      (all_seg _ _ 161 37 seg_201_12
      (all_seg _ _ 198 64 seg_201_13
      (all_seg _ _ 262 54 seg_201_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_202 : checkPhi (phiOf 2 0 2) = true := by
  have h : ((pairs (phiOf 2 0 2)).drop 0).all (checkPair (phiOf 2 0 2)) = true :=
    all_seg _ _ 0 316 seg_202_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_210 : checkPhi (phiOf 2 1 0) = true := by
  have h : ((pairs (phiOf 2 1 0)).drop 0).all (checkPair (phiOf 2 1 0)) = true :=
    all_seg _ _ 0 1 seg_210_0
      (all_seg _ _ 1 1 seg_210_1
      (all_seg _ _ 2 3 seg_210_2
      (all_seg _ _ 5 24 seg_210_3
      (all_seg _ _ 29 27 seg_210_4
      (all_seg _ _ 56 1 seg_210_5
      (all_seg _ _ 57 1 seg_210_6
      (all_seg _ _ 58 3 seg_210_7
      (all_seg _ _ 61 35 seg_210_8
      (all_seg _ _ 96 32 seg_210_9
      (all_seg _ _ 128 17 seg_210_10
      (all_seg _ _ 145 16 seg_210_11
      (all_seg _ _ 161 39 seg_210_12
      (all_seg _ _ 200 54 seg_210_13
      (all_seg _ _ 254 62 seg_210_14
      (all_end _ _ 316 (by decide +kernel))))))))))))))))
  simpa [checkPhi] using h

theorem checkPhi_211 : checkPhi (phiOf 2 1 1) = true := by
  have h : ((pairs (phiOf 2 1 1)).drop 0).all (checkPair (phiOf 2 1 1)) = true :=
    all_seg _ _ 0 216 seg_211_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_212 : checkPhi (phiOf 2 1 2) = true := by
  have h : ((pairs (phiOf 2 1 2)).drop 0).all (checkPair (phiOf 2 1 2)) = true :=
    all_seg _ _ 0 316 seg_212_0
      (all_end _ _ 316 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_220 : checkPhi (phiOf 2 2 0) = true := by
  have h : ((pairs (phiOf 2 2 0)).drop 0).all (checkPair (phiOf 2 2 0)) = true :=
    all_seg _ _ 0 216 seg_220_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_221 : checkPhi (phiOf 2 2 1) = true := by
  have h : ((pairs (phiOf 2 2 1)).drop 0).all (checkPair (phiOf 2 2 1)) = true :=
    all_seg _ _ 0 216 seg_221_0
      (all_end _ _ 216 (by decide +kernel))
  simpa [checkPhi] using h

theorem checkPhi_222 : checkPhi (phiOf 2 2 2) = true := by
  have h : ((pairs (phiOf 2 2 2)).drop 0).all (checkPair (phiOf 2 2 2)) = true :=
    all_seg _ _ 0 144 seg_222_0
      (all_end _ _ 144 (by decide +kernel))
  simpa [checkPhi] using h

/-- **The exhaustive check** over all `27` vertex maps. -/
theorem checkPhi_all (a b c : ZMod 3) : checkPhi (phiOf a b c) = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact checkPhi_000
  · exact checkPhi_001
  · exact checkPhi_002
  · exact checkPhi_010
  · exact checkPhi_011
  · exact checkPhi_012
  · exact checkPhi_020
  · exact checkPhi_021
  · exact checkPhi_022
  · exact checkPhi_100
  · exact checkPhi_101
  · exact checkPhi_102
  · exact checkPhi_110
  · exact checkPhi_111
  · exact checkPhi_112
  · exact checkPhi_120
  · exact checkPhi_121
  · exact checkPhi_122
  · exact checkPhi_200
  · exact checkPhi_201
  · exact checkPhi_202
  · exact checkPhi_210
  · exact checkPhi_211
  · exact checkPhi_212
  · exact checkPhi_220
  · exact checkPhi_221
  · exact checkPhi_222

/-- Every map with entry sum `≤ 9` is one of the candidates. -/
theorem leaf3 (g : GraphMap (braceletGraph 3)) (h : matrixEntrySum g.transitionMatrix ≤ 9) :
    coverB (maskAll g.emap) = false ∨ tCheck g.emap = true := by
  have hsum := entrySum_eq_lenSum g
  simp only [lenSum, allE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
  have hl : ∀ i, 1 ≤ (g.emap i).length := fun i => List.length_pos_iff.mpr (g.ne_nil i)
  have h0 := hl (0, true)
  have h1 := hl (1, true)
  have h2 := hl (2, true)
  have h3 := hl (0, false)
  have h4 := hl (1, false)
  have h5 := hl (2, false)
  have mem : ∀ i m, (g.emap i).length ≤ m → m ≤ 4 → g.emap i ∈ candE g.vmap i m :=
    fun i _ hm hm4 => mem_cands3 (g.isPath i) (g.isReduced i) (g.ne_nil i) hm hm4
  have hc := checkPhi_all (g.vmap 0) (g.vmap 1) (g.vmap 2)
  rw [phiOf_vmap] at hc
  simp only [checkPhi, List.all_eq_true] at hc
  have hp := hc (g.emap (0, true), g.emap (1, true)) (by
    simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨_, mem (0, true) _ (by omega) (by omega), _, mem (1, true) _ (by omega) (by omega), rfl⟩)
  simp only [checkPair, checkRest, List.all_eq_true] at hp
  have hleaf := hp _ (mem (2, true) _ (by omega) (by omega))
    _ (mem (0, false) _ (by omega) (by omega)) _ (mem (1, false) _ (by omega) (by omega))
    _ (mem (2, false) _ (by omega) (by omega))
  have hE : listE [g.emap (0, true), g.emap (1, true), g.emap (2, true), g.emap (0, false),
      g.emap (1, false), g.emap (2, false)] = g.emap := by
    funext e
    revert e
    exact forall_E3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmask : maskAll g.emap = maskOf (g.emap (0, true)) ||| maskOf (g.emap (1, true)) |||
      maskOf (g.emap (2, true)) ||| maskOf (g.emap (0, false)) ||| maskOf (g.emap (1, false)) |||
      maskOf (g.emap (2, false)) := by
    simp only [maskAll, allE, List.foldr_cons, List.foldr_nil, Nat.or_zero, Nat.or_assoc]
  rw [hE, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ← hmask] at hleaf
  exact hleaf


/-! ## The lower bound -/

/-- **Lower bound for the 3-bracelet.** Every irreducible train track map of the 3-bracelet has
stretch factor at least `root3`, the root `> 1` of `x⁶ - x³ - x - 1`. -/
theorem bracelet3_lower (g : GraphMap (braceletGraph 3)) (hg : g.IsIrreducibleTrainTrack) :
    root3 ≤ g.stretchFactor hg := by
  have hcard : Fintype.card (braceletGraph 3).E = 6 := rfl
  have h7 := card_succ_le_entrySum g.transitionMatrix hg.irreducible hg.expanding
  rw [hcard] at h7
  by_cases hs : matrixEntrySum g.transitionMatrix ≤ 9
  · have hcov := coverB_eq_true g hg.irreducible
    rcases leaf3 g hs with h' | h'
    · rw [hcov] at h'
      exact Bool.noConfusion h'
    · have hl : ¬ lenSum g.emap ≤ 6 := by rw [← entrySum_eq_lenSum]; omega
      simp only [tCheck, hl, decide_false, notIrrB_eq_false g hg.irreducible,
        notHEB_eq_false g hg.homotopyEquiv, notTTB_eq_false g hg.trainTrack, Bool.false_or,
        Bool.or_false, Bool.or_eq_true] at h'
      rcases h' with hR | hP
      · exact certR_sound g hg.irreducible hR
      · exact certP_sound g hg.irreducible hP
  · -- Ham–Song: `λ⁶ ≥ 10 - 5 = 5 > root3⁶`
    have hHS := Ham_Song g.transitionMatrix hg.irreducible
    rw [hcard] at hHS
    have hpos : 0 < perronRoot g.transitionMatrix hg.irreducible := by
      obtain ⟨_, _, hp, _⟩ := perronRoot_spec g.transitionMatrix hg.irreducible
      exact hp
    have h10 : (10 : ℝ) ≤ (matrixEntrySum g.transitionMatrix : ℝ) := by exact_mod_cast (by omega : 10 ≤ matrixEntrySum g.transitionMatrix)
    have h5 : (5 : ℝ) ≤ perronRoot g.transitionMatrix hg.irreducible ^ 6 := by
      push_cast at hHS
      linarith
    show root3 ≤ perronRoot g.transitionMatrix hg.irreducible
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hpos.le (by norm_num : (6 : ℕ) ≠ 0)
    linarith [root3_pow_six_lt]

end Bracelet
