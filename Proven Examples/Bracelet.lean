import «Proven Examples».Bracelet.Upper
import «Proven Examples».Bracelet.Lower
import «Proven Examples».Bracelet.Three.Lower

open Matrix TrainTrack

/-!
# The minimal stretch factor of the `n`-bracelet (Lean 4)

The `n`-bracelet `2[0-1] 2[1-2] ⋯ 2[(n-1)-0]` is the `n`-cycle with every edge doubled
(`Bracelet.braceletGraph n`, rank `n + 1`).

* `Bracelet/Upper.lean`: for `n ≥ 3`, an irreducible train track map with stretch factor
  `root n`, the root `> 1` of `xⁿ - x - 1` (`Bracelet.bracelet_upper`).
* `Bracelet/Lower.lean`: for `n ≥ 4`, no irreducible train track map does better
  (`Bracelet.bracelet_lower`).

* `Bracelet/Three.lean`: the case `n = 3`, which is different. The 3-bracelet
  `0-1 0-1 1-2 1-2 2-0 2-0` has minimal stretch factor `root3 ≈ 1.2786`, the root `> 1` of
  `x⁶ - x³ - x - 1` (`Bracelet.bracelet3_lower`, `Bracelet.opt3`). That is smaller than the root of
  `x³ - x - 1` (`≈ 1.3247`). The winding count of `Lower.lean` fails there (a path of length `2`
  can wind `-2 ≡ 1`, like a single edge), so the proof is a kernel-checked enumeration, as for
  `K₄`.
-/

namespace Bracelet

/-- **The bracelet theorem (problem statement).** For `4 ≤ n`, some irreducible train track map of
the `n`-bracelet `2[0-1] 2[1-2] ⋯ 2[(n-1)-0]` has stretch factor `root n` (the root `> 1` of
`xⁿ - x - 1`), and no irreducible train track map of the `n`-bracelet has a smaller one. -/
theorem bracelet_min_stretchFactor {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (∃ (f : GraphMap (braceletGraph n)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = root n) ∧
      ∀ (g : GraphMap (braceletGraph n)) (hg : g.IsIrreducibleTrainTrack),
        root n ≤ g.stretchFactor hg :=
  ⟨bracelet_upper (by omega), fun g hg => bracelet_lower hn g hg⟩

/-- **The 3-bracelet (problem statement).** Some irreducible train track map of the 3-bracelet
`0-1 0-1 1-2 1-2 2-0 2-0` has stretch factor `root3` (the root `> 1` of `x⁶ - x³ - x - 1`,
`≈ 1.2786`), and no irreducible train track map of the 3-bracelet has a smaller one. -/
theorem bracelet3_min_stretchFactor :
    (∃ (f : GraphMap (braceletGraph 3)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = root3) ∧
      ∀ (g : GraphMap (braceletGraph 3)) (hg : g.IsIrreducibleTrainTrack),
        root3 ≤ g.stretchFactor hg :=
  ⟨⟨opt3, opt3_irreducibleTrainTrack, opt3_perronRoot⟩, fun g hg => bracelet3_lower g hg⟩

end Bracelet
