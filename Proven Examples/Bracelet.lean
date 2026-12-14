import «Proven Examples».Bracelet.Upper
import «Proven Examples».Bracelet.Lower

open Matrix TrainTrack

/-!
# The minimal stretch factor of the `n`-bracelet (Lean 4)

The `n`-bracelet `2[0-1] 2[1-2] ⋯ 2[(n-1)-0]` is the `n`-cycle with every edge doubled
(`Bracelet.braceletGraph n`, rank `n + 1`).

* `Bracelet/Upper.lean`: for `n ≥ 3`, an irreducible train track map with stretch factor
  `root n`, the root `> 1` of `xⁿ - x - 1` (`Bracelet.bracelet_upper`).
* `Bracelet/Lower.lean`: for `n ≥ 4`, no irreducible train track map does better
  (`Bracelet.bracelet_lower`).

The case `n = 3` is different and is not covered here. For the 3-bracelet
`0-1 0-1 1-2 1-2 2-0 2-0` the website's search gives `x⁶ - x³ - x - 1` (`λ ≈ 1.2786`). That is
smaller than the root of `x³ - x - 1` (`≈ 1.3247`). The pair-cost count of step 2 of the lower
bound fails there: for `n = 3` a path of length `2` can wind `-2 ≡ 1`, like a single edge.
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

end Bracelet
