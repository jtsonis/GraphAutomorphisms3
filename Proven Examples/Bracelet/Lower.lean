import «Proven Examples».Bracelet.Upper
import PerronFrobenius.Subinvariant

open Matrix TrainTrack

/-!
# Bracelets: the lower bound (Lean 4)

For `n ≥ 4`, every irreducible train track map of the `n`-bracelet has stretch factor at least
`root n`, the root `> 1` of `xⁿ - x - 1` (`Bracelet.bracelet_lower`).

## Proof

Write `μ = root n` and `λ` for the stretch factor of `f`, with transition matrix `M`. The
train track property is not used: only irreducibility and the action on `H₁`.

1. **Entry sum** (`HamSong`). If the entry sum is at least `2n + 4`, then
   `λ^(2n) ≥ 5 > (μ + 1)² = μ^(2n)`. So assume it is at most `2n + 3`. It is at least `2n + 1`
   (`card_succ_le_entrySum`).
2. **Winding** (`wind`). A path from `u` to `w` has signed length `≡ w - u (mod n)`, bounded by its
   length and of the same parity. The two edges of a pair have images with the same endpoints.
   So their lengths cannot be `1` and `2` when `n ≥ 4`: a pair whose images are not both single
   letters costs at least two extra letters. Hence there is exactly one such *bad* pair `p`.
   Its total length is `4` or `5` (`unique_bad`).
3. **Good pairs.** For `r ≠ p`, `f(aᵣ)` and `f(bᵣ)` are single letters on the two different edges
   of one pair `π r`, with the same orientation (`good_form`). Different letters come from
   injectivity on `H₁`. Also `π` is injective (`pr_injective`).
4. **Rotation.** Consecutive good pairs have the same orientation, or two good pairs would share
   their image pair. So the vertex map steps by `±1` along the good pairs. A step of `-1` makes
   `π` an involution, and a pair with `π r ≠ p` would span a closed set of edges, contradicting
   irreducibility. So `φ(i) = i + k` and `π r = r + k`, and the edges of `p` map to paths from
   `q = p + k` to `q + 1` (`rotation`).
5. **Depth** (`depth`, `tip`). Let `σ e` be the first edge of `f(e)`. A good edge has the
   single arc `e → σ e`, so every edge reaches `p` along `σ`. The depth is the number of steps,
   and the tip is the edge of `p` it reaches. The two edges of a pair have equal depths and
   different tips (`pair_depth`). The pairs along a `σ`-orbit are distinct, so the depth is at
   most `n - 1` (`depth_le`). Pairs other than `q` have depth at most `n - 2`.
6. **Roots.** The images of `p` have winding `1` or `1 - n`. In the latter case the path avoids
   the pair `q`. Surjectivity on `H₁` makes the `2 × 2` matrix of `q`-coordinates of `f(aₚ)`,
   `f(bₚ)` unimodular (`det_unit`), so both wind once. Then their lengths are `1` and `3`: one
   root `t₁ ↦ y ∈ q`, the other `t₃ ↦ x c d̄`, `c̄ d x` (with `c, d` the two edges of `q ± 1`), or
   `y x̄ y`, where `x` is the other edge of `q`. The determinant rules out the other shapes.
   Irreducibility forces the tip of `y` to be `t₃`.
7. **Test vector.** `v e = U(tip e) / μ^(depth e)` with `U t₁ = 1`, `U t₃ = μ + 1`. It is exact on
   good rows. Row `t₁` gives `(μ + 1) / μ^(n-1) = μ`. Row `t₃` gives at least
   `1/μ^(n-1) + (μ + 2)/μ^(n-2) = μ(μ + 1)`, or `1/μ^(n-1) + 2μ ≥ μ(μ + 1)` (as `μ² ≤ 2`).
   So `μ ≤ λ` (`le_perronRoot_of_le_mulVec`).
-/

namespace Bracelet

variable {n : ℕ} [NeZero n]

/-! ## Winding -/

section Wind

/-- The signed length of a word: `+1` per forward letter, `-1` per backward letter. -/
def wind (l : List (braceletGraph n).Letter) : ℤ := (l.map fun a => if a.2 then 1 else -1).sum

@[simp] lemma wind_nil : wind ([] : List (braceletGraph n).Letter) = 0 := rfl

@[simp] lemma wind_cons (a : (braceletGraph n).Letter) (l : List (braceletGraph n).Letter) :
    wind (a :: l) = (if a.2 then 1 else -1) + wind l := by
  simp [wind]

lemma wind_bound (l : List (braceletGraph n).Letter) :
    -(l.length : ℤ) ≤ wind l ∧ wind l ≤ l.length ∧ ((l.length : ℤ) - wind l) % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨x, b⟩ := a
    rw [wind_cons, List.length_cons]
    cases b <;> simp <;> omega

lemma wind_path {u w : ZMod n} {l : List (braceletGraph n).Letter}
    (h : (braceletGraph n).IsPath u w l) : ((wind l : ℤ) : ZMod n) = w - u := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at h; simp [h]
  | cons a l ih =>
    obtain ⟨hs, hp⟩ := h
    rw [wind_cons, Int.cast_add, ih hp, ← hs]
    obtain ⟨⟨i, c⟩, b⟩ := a
    cases b <;> simp [Graph.start, Graph.finish] <;> ring

/-- A word of signed length `-length` runs backwards. -/
lemma neg_of_wind {l : List (braceletGraph n).Letter} (h : wind l = -(l.length : ℤ)) :
    ∀ a ∈ l, a.2 = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hb := wind_bound l
    obtain ⟨x, b⟩ := a
    rw [wind_cons, List.length_cons] at h
    cases b
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · exact ih (by simp at h; omega) a ha
    · simp at h; omega

/-- The letters of a backward path from `u` lie in the pairs `u - 1, …, u - length`. -/
lemma neg_path_pairs {u w : ZMod n} {l : List (braceletGraph n).Letter}
    (h : (braceletGraph n).IsPath u w l) (hneg : ∀ a ∈ l, a.2 = false) :
    ∀ a ∈ l, ∃ j : ℕ, 1 ≤ j ∧ j ≤ l.length ∧ a.1.1 = u - j := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hs, hp⟩ := h
    have ha : a.2 = false := hneg a (by simp)
    obtain ⟨⟨i, c⟩, b⟩ := a
    simp only at ha
    subst ha
    simp only [Graph.start, Graph.finish, Bool.false_eq_true, ite_false] at hs hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨1, le_rfl, by simp, by simp only [Nat.cast_one]; linear_combination hs⟩
    · obtain ⟨j, hj1, hj2, hj⟩ := ih hp (fun a ha => hneg a (List.mem_cons_of_mem _ ha)) x hx
      exact ⟨j + 1, by omega, by simp; omega, by rw [hj]; push_cast; linear_combination hs⟩

/-- A backward path shorter than `n` does not cross the pair at its start. -/
lemma neg_path_avoid {u w : ZMod n} {l : List (braceletGraph n).Letter}
    (h : (braceletGraph n).IsPath u w l) (hneg : ∀ a ∈ l, a.2 = false) (hlen : l.length < n)
    (c : Bool) : (braceletGraph n).signedVec l (u, c) = 0 := by
  have hcount : l.countP (fun a => a.1 = (u, c)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha hac
    obtain ⟨j, hj1, hj2, hj⟩ := neg_path_pairs h hneg a ha
    simp only [decide_eq_true_eq] at hac
    rw [hac] at hj
    have : (j : ZMod n) = 0 := by linear_combination hj
    exact natCast_ne_zero (by omega) (by omega) this
  have := (Graph.signedVec_bound l (u, c)).1
  rw [hcount] at this
  simpa using this

/-- A one-letter path from `u` to `u + 1` crosses a pair `u` forwards. -/
lemma single_path (hn : 3 ≤ n) {u : ZMod n} {a : (braceletGraph n).Letter}
    (h : (braceletGraph n).IsPath u (u + 1) [a]) : ∃ c, a = ((u, c), true) := by
  obtain ⟨⟨i, c⟩, b⟩ := a
  simp only [Graph.isPath_cons, Graph.isPath_nil, Graph.start, Graph.finish] at h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    exact absurd (by linear_combination h.1 - h.2) (two_ne_zero' hn)
  · simp only [ite_true] at h
    exact ⟨c, by rw [h.1]⟩

/-- Two letters with the same endpoints have the same orientation and lie in the same pair. -/
lemma letter_eq (hn : 3 ≤ n) {x y : (braceletGraph n).Letter}
    (hs : (braceletGraph n).start x = (braceletGraph n).start y)
    (hf : (braceletGraph n).finish x = (braceletGraph n).finish y) : x.2 = y.2 ∧ x.1.1 = y.1.1 := by
  obtain ⟨⟨i, c⟩, b⟩ := x
  obtain ⟨⟨j, d⟩, b'⟩ := y
  cases b <;> cases b' <;> simp [Graph.start, Graph.finish] at hs hf ⊢
  · exact hf
  · exact two_ne_zero' hn (by linear_combination hs - hf)
  · exact two_ne_zero' hn (by linear_combination hf - hs)
  · exact hs

omit [NeZero n] in
lemma natCast_ne_of_lt {p : ZMod n} {j : ℕ} (hj : j + 1 < n) : p + 1 + (j : ZMod n) ≠ p := by
  intro h
  have : ((j + 1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
  exact natCast_ne_zero (by omega) hj this

lemma eq_add_val (r p : ZMod n) : r = p + 1 + (((r - p - 1).val : ℕ) : ZMod n) := by
  rw [ZMod.natCast_zmod_val]; ring

lemma val_succ_lt (hn : 2 ≤ n) {r p : ZMod n} (hr : r ≠ p) : (r - p - 1).val + 1 < n := by
  have h : r - p - 1 + 1 ≠ 0 := by
    intro h; exact hr (by linear_combination h)
  rw [← val_add_one_of_ne hn h]
  exact ZMod.val_lt _


/-- A reduced three-letter path from `u` to `u + 1` with signed length `1`: `x c d̄`, `c̄ d x` or
`x ȳ x`. -/
lemma three_path {u : ZMod n} {l : List (braceletGraph n).Letter}
    (hp : (braceletGraph n).IsPath u (u + 1) l) (hl : l.length = 3) (hw : wind l = 1)
    (hr : FreeGroup.IsReduced l) :
    (∃ d e, l = [((u, d), true), ((u + 1, e), true), ((u + 1, !e), false)]) ∨
    (∃ d e, l = [((u - 1, e), false), ((u - 1, !e), true), ((u, d), true)]) ∨
    (∃ d, l = [((u, d), true), ((u, !d), false), ((u, d), true)]) := by
  obtain ⟨a1, a2, a3, rfl⟩ := List.length_eq_three.mp hl
  obtain ⟨⟨i1, c1⟩, s1⟩ := a1
  obtain ⟨⟨i2, c2⟩, s2⟩ := a2
  obtain ⟨⟨i3, c3⟩, s3⟩ := a3
  simp only [Graph.isPath_cons, Graph.isPath_nil, Graph.start, Graph.finish] at hp
  simp only [FreeGroup.IsReduced, List.isChain_cons_cons, List.isChain_singleton,
    and_true] at hr
  have hb : ∀ b b' : Bool, b ≠ b' → b' = !b := by decide
  cases s1 <;> cases s2 <;> cases s3 <;> simp at hw hp hr
  · -- `c̄ d x`
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have e1 : i1 = u - 1 := by linear_combination h1
    have e2 : i2 = u - 1 := by rw [h2, e1]
    have hc : c2 = !c1 := hb _ _ (hr (by rw [e1, e2]))
    right; left
    exact ⟨c3, c1, by rw [e1, e2, h4, hc]⟩
  · -- `x ȳ x`
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have e2 : i2 = u := by rw [h2, h1]
    have hc2 : c2 = !c1 := hb _ _ (hr.1 (by rw [h1, e2]))
    have hc3 : c3 = !c2 := hb _ _ (hr.2 (by rw [e2, h4]))
    right; right
    exact ⟨c1, by rw [h1, e2, h4, hc3, hc2, Bool.not_not]⟩
  · -- `x c d̄`
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have e2 : i2 = u + 1 := by rw [h2, h1]
    have hc : c3 = !c2 := hb _ _ (hr (by rw [e2, h4]))
    left
    exact ⟨c1, c2, by rw [h1, e2, h4, hc]⟩

end Wind

/-! ## Pairs and costs -/

section Costs

variable (f : GraphMap (braceletGraph n))

lemma sum_countP (l : List (braceletGraph n).Letter) :
    ∑ e', l.countP (fun a => a.1 = e') = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

lemma entrySum_eq :
    matrixEntrySum f.transitionMatrix = ∑ r : ZMod n,
      ((f.emap (r, true)).length + (f.emap (r, false)).length) := by
  rw [matrixEntrySum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  simp only [GraphMap.transitionMatrix]
  exact congrArg₂ (· + ·) (sum_countP _) (sum_countP _)

lemma length_pos (e : (braceletGraph n).E) : 1 ≤ (f.emap e).length :=
  List.length_pos_of_ne_nil (f.ne_nil e)

lemma wind_dvd (r : ZMod n) :
    (n : ℤ) ∣ wind (f.emap (r, true)) - wind (f.emap (r, false)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [wind_path (f.isPath _), wind_path (f.isPath _)]
  simp

/-- The images of a pair never have lengths `1` and `2`. -/
lemma cost_ne_three (hn : 4 ≤ n) (r : ZMod n) :
    (f.emap (r, true)).length + (f.emap (r, false)).length ≠ 3 := by
  intro h
  have hd := wind_dvd f r
  have b1 := wind_bound (f.emap (r, true))
  have b2 := wind_bound (f.emap (r, false))
  have p1 := length_pos f (r, true)
  have p2 := length_pos f (r, false)
  have hz := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-- With entry sum between `2n + 1` and `2n + 3`, exactly one pair is bad. -/
lemma unique_bad (hn : 4 ≤ n) (hlo : 2 * n + 1 ≤ matrixEntrySum f.transitionMatrix)
    (hhi : matrixEntrySum f.transitionMatrix ≤ 2 * n + 3) :
    ∃ p : ZMod n, 4 ≤ (f.emap (p, true)).length + (f.emap (p, false)).length ∧
      (f.emap (p, true)).length + (f.emap (p, false)).length ≤ 5 ∧
      ∀ r, r ≠ p → (f.emap (r, true)).length = 1 ∧ (f.emap (r, false)).length = 1 := by
  set g : ZMod n → ℕ := fun r => (f.emap (r, true)).length + (f.emap (r, false)).length
  rw [entrySum_eq] at hlo hhi
  change 2 * n + 1 ≤ ∑ r, g r at hlo
  change ∑ r, g r ≤ 2 * n + 3 at hhi
  have hg : ∀ r, g r = (g r - 2) + 2 := fun r => by
    have := length_pos f (r, true); have := length_pos f (r, false); simp only [g]; omega
  have hsplit : ∑ r, g r = ∑ r, (g r - 2) + 2 * n := by
    calc ∑ r, g r = ∑ r, ((g r - 2) + 2) := Finset.sum_congr rfl fun r _ => hg r
      _ = ∑ r, (g r - 2) + 2 * n := by
        rw [Finset.sum_add_distrib]; simp [ZMod.card, mul_comm]
  have hpair : ∀ p r, p ≠ r → (g p - 2) + (g r - 2) ≤ ∑ r, (g r - 2) := fun p r h =>
    calc (g p - 2) + (g r - 2) = ∑ x ∈ {p, r}, (g x - 2) := (Finset.sum_pair (f := fun x => g x - 2) h).symm
      _ ≤ ∑ r, (g r - 2) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hone : ∀ p, g p - 2 ≤ ∑ r, (g r - 2) := fun p =>
    Finset.single_le_sum (f := fun r => g r - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  obtain ⟨p, hp⟩ : ∃ p, 3 ≤ g p := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : ∑ r, (g r - 2) = 0 := Finset.sum_eq_zero fun r _ => by have := h r; omega
    omega
  have hp4 : 4 ≤ g p := by have := cost_ne_three f hn p; simp only [g] at hp ⊢; omega
  refine ⟨p, hp4, show g p ≤ 5 by have := hone p; omega, fun r hr => ?_⟩
  have h1 := length_pos f (r, true)
  have h2 := length_pos f (r, false)
  by_contra hne
  have h3 : 3 ≤ g r := by simp only [g]; omega
  have h4 : 4 ≤ g r := by have := cost_ne_three f hn r; simp only [g] at h3 ⊢; omega
  have := hpair p r (Ne.symm hr)
  omega

end Costs

/-! ## Homology: bigons and good pairs -/

section Good

variable (f : GraphMap (braceletGraph n))

/-- The bigon `aᵣ - bᵣ`. -/
def bigon (r : ZMod n) : (braceletGraph n).E → ℤ := Pi.single (r, true) 1 - Pi.single (r, false) 1

lemma bigon_mem (r : ZMod n) : bigon r ∈ (braceletGraph n).cycles := by
  show Graph.boundary _ _ = 0
  rw [bigon, sub_eq_add_neg, Graph.boundary_add, Graph.boundary_neg, Graph.boundary_single,
    Graph.boundary_single]
  simp

lemma bigon_vecMul (r : ZMod n) :
    bigon r ᵥ* f.signedMatrix = f.signedMatrix (r, true) - f.signedMatrix (r, false) := by
  ext e
  simp [bigon, Matrix.sub_vecMul]

lemma bigon_apply (r r' : ZMod n) (c' : Bool) :
    bigon r (r', c') = if r' = r then (if c' then 1 else -1) else 0 := by
  by_cases h : r' = r
  · subst h; cases c' <;> simp [bigon]
  · simp [bigon, h]

/-- A cycle with image `0` is `0`. -/
lemma eq_zero_of_vecMul (hf : f.IsHomotopyEquiv) {γ : (braceletGraph n).E → ℤ}
    (hγ : γ ∈ (braceletGraph n).cycles) (h : γ ᵥ* f.signedMatrix = 0) : γ = 0 :=
  (f.cycles_bijOn hf).injOn hγ (show Graph.boundary _ 0 = 0 from Graph.boundary_zero)
    (by simp only [zero_vecMul]; exact h)

lemma emap_ne (hf : f.IsHomotopyEquiv) (r : ZMod n) : f.emap (r, true) ≠ f.emap (r, false) := by
  intro h
  have h0 := eq_zero_of_vecMul f hf (bigon_mem r) (by
    rw [bigon_vecMul f r]; simp [GraphMap.signedMatrix, h])
  have := congrFun h0 (r, true)
  simp [bigon] at this

/-- A good pair maps to the two edges of one pair, with one orientation. -/
lemma good_form (hn : 3 ≤ n) (hf : f.IsHomotopyEquiv) {r : ZMod n}
    (h1 : (f.emap (r, true)).length = 1) (h2 : (f.emap (r, false)).length = 1) :
    ∃ (j : ZMod n) (c s : Bool), f.emap (r, true) = [((j, c), s)] ∧
      f.emap (r, false) = [((j, !c), s)] := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h2
  have px := f.isPath (r, true)
  have py := f.isPath (r, false)
  rw [hx] at px
  rw [hy] at py
  simp only [Graph.isPath_cons, Graph.isPath_nil] at px py
  obtain ⟨hs, hj⟩ := letter_eq hn (px.1.trans py.1.symm) (px.2.trans py.2.symm)
  have hne := emap_ne f hf r
  rw [hx, hy] at hne
  obtain ⟨⟨i, c⟩, s⟩ := x
  obtain ⟨⟨i', c'⟩, s'⟩ := y
  simp only at hs hj
  subst hs hj
  refine ⟨i, c, s, hx, ?_⟩
  rw [hy]
  cases c <;> cases c' <;> simp_all

end Good

/-! ## The rotation -/

section Rotation

variable (f : GraphMap (braceletGraph n))

/-- The first letter of `f(e)`. -/
def lead (e : (braceletGraph n).E) : (braceletGraph n).Letter := (f.emap e).headD ((0, true), true)

/-- The pair hit by a good pair `r`. -/
def pr (r : ZMod n) : ZMod n := (lead f (r, true)).1.1

/-- The orientation of the images of a good pair `r`. -/
def sg (r : ZMod n) : Bool := (lead f (r, true)).2

lemma boundary_zsmul (k : ℤ) (c : (braceletGraph n).E → ℤ) :
    (braceletGraph n).boundary (k • c) = k • (braceletGraph n).boundary c := by
  ext v
  simp [Graph.boundary, Finset.mul_sum, mul_assoc]

lemma trans_single {e : (braceletGraph n).E} {x : (braceletGraph n).Letter} (h : f.emap e = [x])
    {e' : (braceletGraph n).E} (h' : 0 < f.transitionMatrix e e') : e' = x.1 := by
  obtain ⟨a, ha, hae⟩ := List.countP_pos_iff.mp h'
  rw [h, List.mem_singleton] at ha
  subst ha
  exact (by simpa using hae : a.1 = e').symm

/-- An edge set closed under transitions is everything or nothing. -/
lemma not_closed (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (X : Set (braceletGraph n).E)
    (hX : ∀ e ∈ X, ∀ e', 0 < f.transitionMatrix e e' → e' ∈ X) {a b : (braceletGraph n).E}
    (ha : a ∈ X) (hb : b ∉ X) : False := by
  have h := (isIrreducible_nat_iff_transGen _).mp hirr a b
  have : ∀ y, Relation.TransGen (fun a b => 0 < f.transitionMatrix a b) a y → y ∈ X := by
    intro y hy
    induction hy with
    | single h => exact hX _ ha _ h
    | tail _ h ih => exact hX _ ih _ h
  exact hb (this b h)

variable (hn : 4 ≤ n) (hf : f.IsHomotopyEquiv) {p : ZMod n}
  (hgood : ∀ r, r ≠ p → (f.emap (r, true)).length = 1 ∧ (f.emap (r, false)).length = 1)

include hn hf hgood

lemma good_eq {r : ZMod n} (hr : r ≠ p) :
    f.emap (r, true) = [((pr f r, (lead f (r, true)).1.2), sg f r)] ∧
      f.emap (r, false) = [((pr f r, !(lead f (r, true)).1.2), sg f r)] := by
  obtain ⟨j, c, s, h1, h2⟩ := good_form f (by omega) hf (hgood r hr).1 (hgood r hr).2
  simp [pr, sg, lead, h1, h2]

lemma endpoints {r : ZMod n} (hr : r ≠ p) :
    f.vmap r = pr f r + (if sg f r then 0 else 1) ∧
      f.vmap (r + 1) = pr f r + (if sg f r then 1 else 0) := by
  have h := f.isPath (r, true)
  rw [(good_eq f hn hf hgood hr).1] at h
  obtain ⟨h1, h2⟩ := h
  have h2' : _ = _ := h2
  cases hs : sg f r <;> simp_all [Graph.start, Graph.finish]

/-- The images of a good bigon. -/
lemma bigon_image {r : ZMod n} (hr : r ≠ p) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ bigon r ᵥ* f.signedMatrix = κ • bigon (pr f r) := by
  obtain ⟨h1, h2⟩ := good_eq f hn hf hgood hr
  rw [bigon_vecMul, GraphMap.signedMatrix, GraphMap.signedMatrix, h1, h2]
  refine ⟨(if sg f r then 1 else -1) * (if (lead f (r, true)).1.2 then 1 else -1),
    by cases sg f r <;> cases (lead f (r, true)).1.2 <;> simp, ?_⟩
  ext e
  cases sg f r <;> cases (lead f (r, true)).1.2 <;>
    simp [Graph.signedVec, bigon, Pi.single_apply] <;> ring

lemma pr_injective {r r' : ZMod n} (hr : r ≠ p) (hr' : r' ≠ p) (h : pr f r = pr f r') :
    r = r' := by
  by_contra hne
  obtain ⟨κ, hκ, hk⟩ := bigon_image f hn hf hgood hr
  obtain ⟨κ', hκ', hk'⟩ := bigon_image f hn hf hgood hr'
  have hmem : κ' • bigon r - κ • bigon r' ∈ (braceletGraph n).cycles := by
    show Graph.boundary _ _ = 0
    rw [sub_eq_add_neg, Graph.boundary_add, Graph.boundary_neg, boundary_zsmul, boundary_zsmul,
      bigon_mem r, bigon_mem r']
    simp
  have h0 := eq_zero_of_vecMul f hf hmem (by
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hk, hk', h, smul_smul,
      smul_smul, mul_comm, sub_self])
  have := congrFun h0 (r, true)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bigon_apply, hne, Pi.zero_apply,
    ite_true, ite_false, mul_zero, sub_zero, mul_one] at this
  rcases hκ' with rfl | rfl <;> simp at this

/-- Consecutive good pairs have the same orientation. -/
lemma sg_succ {r : ZMod n} (hr : r ≠ p) (hr1 : r + 1 ≠ p) : sg f (r + 1) = sg f r := by
  have e1 := (endpoints f hn hf hgood hr).2
  have e2 := (endpoints f hn hf hgood hr1).1
  by_contra hne
  have hpr : pr f r = pr f (r + 1) := by
    cases h1 : sg f r <;> cases h2 : sg f (r + 1) <;> simp_all
  have := pr_injective f hn hf hgood hr hr1 hpr
  exact one_ne_zero' (n := n) (by omega) (by linear_combination -this)

/-- All good pairs have the orientation of `p + 1`. -/
lemma sg_const {r : ZMod n} (hr : r ≠ p) : sg f r = sg f (p + 1) := by
  have key : ∀ j : ℕ, j + 1 < n → sg f (p + 1 + j) = sg f (p + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 : p + 1 + (j : ZMod n) ≠ p := natCast_ne_of_lt (by omega)
      have h2 : p + 1 + (j : ZMod n) + 1 ≠ p := by
        have := natCast_ne_of_lt (p := p) (j := j + 1) hj; push_cast at this
        rwa [← add_assoc] at this
      rw [Nat.cast_succ, ← add_assoc, sg_succ f hn hf hgood h1 h2, ih (by omega)]
  rw [eq_add_val r p]
  exact key _ (val_succ_lt (by omega) hr)

/-- The vertex map steps by `δ = ±1` along the good pairs. -/
lemma vmap_formula (r : ZMod n) :
    f.vmap r = f.vmap (p + 1) + (r - p - 1) * (if sg f (p + 1) then 1 else -1) := by
  set δ : ZMod n := if sg f (p + 1) then 1 else -1
  have step : ∀ r, r ≠ p → f.vmap (r + 1) = f.vmap r + δ := by
    intro r hr
    obtain ⟨e1, e2⟩ := endpoints f hn hf hgood hr
    have hs := sg_const f hn hf hgood hr
    rw [e1, e2, hs]
    simp only [δ]
    cases sg f (p + 1) <;> simp
  have key : ∀ j : ℕ, j < n → f.vmap (p + 1 + j) = f.vmap (p + 1) + j * δ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ, ← add_assoc, step _ (natCast_ne_of_lt hj), ih (by omega)]
      ring
  have := key _ (ZMod.val_lt (r - p - 1))
  rw [ZMod.natCast_zmod_val] at this
  rwa [show p + 1 + (r - p - 1) = r by ring] at this

/-- **Rotation.** The vertex map is a rotation `i ↦ i + k`, all good pairs map forwards, and
`π r = r + k`. -/
theorem rotation (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ∃ k : ZMod n, (∀ r, f.vmap r = r + k) ∧ ∀ r, r ≠ p → sg f r = true ∧ pr f r = r + k := by
  have hform := vmap_formula f hn hf hgood
  cases hs : sg f (p + 1)
  · -- a reflection: `π` is an involution, which leaves a closed pair of pairs
    exfalso
    simp only [hs, Bool.false_eq_true, ite_false] at hform
    set C := f.vmap (p + 1) + p
    have hpr : ∀ r, r ≠ p → pr f r = C - r := by
      intro r hr
      have e2 := (endpoints f hn hf hgood hr).2
      rw [sg_const f hn hf hgood hr, hs] at e2
      simp only [Bool.false_eq_true, ite_false, add_zero] at e2
      rw [← e2, hform]; ring
    have h1p : p + 1 ≠ p := fun h => one_ne_zero' (n := n) (by omega) (by linear_combination h)
    have h2p : p + 2 ≠ p := fun h => two_ne_zero' (n := n) (by omega) (by linear_combination h)
    obtain ⟨r0, hr0, hr1⟩ : ∃ r0, r0 ≠ p ∧ C - r0 ≠ p := by
      by_cases h : C - (p + 1) = p
      · refine ⟨p + 2, h2p, fun h' => one_ne_zero' (n := n) (by omega) ?_⟩
        linear_combination h - h'
      · exact ⟨p + 1, h1p, h⟩
    set r1 := C - r0
    have hpr0 : pr f r0 = r1 := hpr r0 hr0
    have hpr1 : pr f r1 = r0 := by rw [hpr r1 hr1]; ring
    refine not_closed f hirr {e | e.1 = r0 ∨ e.1 = r1} ?_ (a := (r0, true)) (b := (p, true))
      (by simp) (by simp [Ne.symm hr0, Ne.symm hr1])
    rintro ⟨i, c⟩ hi e' he'
    have hi' : i ≠ p := by rcases hi with h | h <;> simp only at h <;> rw [h] <;> assumption
    have hx : f.emap (i, c) = [((pr f i, if c then (lead f (i, true)).1.2
        else !(lead f (i, true)).1.2), sg f i)] := by
      cases c
      · exact (good_eq f hn hf hgood hi').2
      · exact (good_eq f hn hf hgood hi').1
    rw [trans_single f hx he']
    rcases hi with h | h <;> simp only at h <;> subst h
    · simp [hpr0]
    · simp [hpr1]
  · refine ⟨f.vmap (p + 1) - p - 1, fun r => by rw [hform, hs]; simp; ring,
      fun r hr => ?_⟩
    have hsr : sg f r = true := by rw [sg_const f hn hf hgood hr, hs]
    refine ⟨hsr, ?_⟩
    have e1 := (endpoints f hn hf hgood hr).1
    rw [hsr] at e1
    simp only [ite_true, add_zero] at e1
    rw [← e1, hform, hs]; simp; ring

end Rotation

/-! ## Depth -/

section Depth

variable (f : GraphMap (braceletGraph n))

/-- The first edge of `f(e)`: for a good edge, the only edge of `f(e)`. -/
def sig (e : (braceletGraph n).E) : (braceletGraph n).E := (lead f e).1

open Classical in
/-- The number of `sig`-steps from `e` to the pair `p`. -/
noncomputable def depth (p : ZMod n) (e : (braceletGraph n).E) : ℕ :=
  if h : ∃ j, ((sig f)^[j] e).1 = p then Nat.find h else 0

/-- The edge of `p` that `e` reaches along `sig`. -/
noncomputable def tip (p : ZMod n) (e : (braceletGraph n).E) : (braceletGraph n).E :=
  (sig f)^[depth f p e] e

variable (hn : 4 ≤ n) (hf : f.IsHomotopyEquiv) {p : ZMod n}
  (hgood : ∀ r, r ≠ p → (f.emap (r, true)).length = 1 ∧ (f.emap (r, false)).length = 1)

include hn hf hgood

lemma emap_good {e : (braceletGraph n).E} (he : e.1 ≠ p) : f.emap e = [lead f e] := by
  obtain ⟨r, c⟩ := e
  obtain ⟨h1, h2⟩ := good_eq f hn hf hgood he
  cases c
  · show f.emap (r, false) = [(f.emap (r, false)).headD _]
    rw [h2]; rfl
  · exact h1

lemma sig_false {r : ZMod n} (hr : r ≠ p) :
    sig f (r, false) = (pr f r, !(lead f (r, true)).1.2) := by
  show ((f.emap (r, false)).headD _).1 = _
  rw [(good_eq f hn hf hgood hr).2]; rfl

lemma sig_pair {r : ZMod n} (hr : r ≠ p) (c : Bool) :
    sig f (r, !c) = ((sig f (r, c)).1, !(sig f (r, c)).2) := by
  have hT : sig f (r, true) = (pr f r, (lead f (r, true)).1.2) := rfl
  cases c
  · rw [Bool.not_false, hT, sig_false f hn hf hgood hr]; simp
  · rw [Bool.not_true, hT, sig_false f hn hf hgood hr]

lemma sig_fst {r : ZMod n} (hr : r ≠ p) (c : Bool) : (sig f (r, c)).1 = pr f r := by
  cases c
  · rw [sig_false f hn hf hgood hr]
  · rfl

lemma trans_good {e e' : (braceletGraph n).E} (he : e.1 ≠ p)
    (h : 0 < f.transitionMatrix e e') : e' = sig f e :=
  trans_single f (emap_good f hn hf hgood he) h

variable (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)

include hirr

lemma reach (e : (braceletGraph n).E) : ∃ j, ((sig f)^[j] e).1 = p := by
  have h := (isIrreducible_nat_iff_transGen _).mp hirr e (p, true)
  induction h using Relation.TransGen.head_induction_on with
  | single hab =>
    rename_i a
    by_cases ha : a.1 = p
    · exact ⟨0, ha⟩
    · exact ⟨1, by simp [← trans_good f hn hf hgood ha hab]⟩
  | head hac _ ih =>
    rename_i a c _
    by_cases ha : a.1 = p
    · exact ⟨0, ha⟩
    · obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, ← trans_good f hn hf hgood ha hac]; exact hj⟩

lemma depth_spec (e : (braceletGraph n).E) : ((sig f)^[depth f p e] e).1 = p := by
  have h := reach f hn hf hgood hirr e
  unfold depth
  split_ifs
  exact Nat.find_spec h

lemma depth_le_of {e : (braceletGraph n).E} {j : ℕ} (hj : ((sig f)^[j] e).1 = p) :
    depth f p e ≤ j := by
  have h := reach f hn hf hgood hirr e
  unfold depth
  split_ifs
  exact Nat.find_min' h hj

lemma tip_fst (e : (braceletGraph n).E) : (tip f p e).1 = p := depth_spec f hn hf hgood hirr e

lemma depth_eq_zero {e : (braceletGraph n).E} : depth f p e = 0 ↔ e.1 = p := by
  constructor
  · intro h; have := depth_spec f hn hf hgood hirr e; rwa [h] at this
  · intro h; exact Nat.le_zero.mp (depth_le_of f hn hf hgood hirr (j := 0) h)

lemma depth_succ {e : (braceletGraph n).E} (he : e.1 ≠ p) :
    depth f p e = depth f p (sig f e) + 1 := by
  apply le_antisymm
  · apply depth_le_of f hn hf hgood hirr
    rw [Function.iterate_succ_apply]
    exact depth_spec f hn hf hgood hirr _
  · obtain ⟨m, hm⟩ : ∃ m, depth f p e = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => he ((depth_eq_zero f hn hf hgood hirr).mp h)
    rw [hm, add_le_add_iff_right]
    apply depth_le_of f hn hf hgood hirr
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm]
    exact depth_spec f hn hf hgood hirr e

lemma tip_succ {e : (braceletGraph n).E} (he : e.1 ≠ p) : tip f p e = tip f p (sig f e) := by
  rw [tip, tip, depth_succ f hn hf hgood hirr he, Function.iterate_succ_apply]

lemma tip_root {e : (braceletGraph n).E} (he : e.1 = p) : tip f p e = e := by
  rw [tip, (depth_eq_zero f hn hf hgood hirr).mpr he]; rfl

/-- The two edges of a pair have equal depths and different tips. -/
lemma pair_depth : ∀ (m : ℕ) (r : ZMod n) (c : Bool), depth f p (r, c) = m →
    depth f p (r, !c) = m ∧ tip f p (r, c) ≠ tip f p (r, !c) := by
  intro m
  induction m with
  | zero =>
    intro r c h
    have hr : r = p := (depth_eq_zero f hn hf hgood hirr).mp h
    subst hr
    refine ⟨(depth_eq_zero f hn hf hgood hirr).mpr rfl, ?_⟩
    rw [tip_root f hn hf hgood hirr rfl, tip_root f hn hf hgood hirr rfl]
    simp
  | succ m ih =>
    intro r c h
    have hr : r ≠ p := fun hr => by
      have := (depth_eq_zero f hn hf hgood hirr).mpr (show (r, c).1 = p from hr); omega
    rw [depth_succ f hn hf hgood hirr hr] at h
    have hsig := sig_pair f hn hf hgood hr c
    obtain ⟨ih1, ih2⟩ := ih (sig f (r, c)).1 (sig f (r, c)).2 (by simpa using h)
    refine ⟨?_, ?_⟩
    · rw [depth_succ f hn hf hgood hirr hr, hsig, ih1]
    · rw [tip_succ f hn hf hgood hirr (e := (r, c)) hr,
        tip_succ f hn hf hgood hirr (e := (r, !c)) hr, hsig]
      simpa using ih2

lemma depth_pair (r : ZMod n) (c c' : Bool) : depth f p (r, c') = depth f p (r, c) := by
  by_cases h : c' = c
  · rw [h]
  · rw [show c' = !c by cases c <;> cases c' <;> simp_all]
    exact (pair_depth f hn hf hgood hirr _ r c rfl).1

lemma depth_iter (e : (braceletGraph n).E) :
    ∀ j, j ≤ depth f p e → depth f p ((sig f)^[j] e) = depth f p e - j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hne : ((sig f)^[j] e).1 ≠ p := fun h => by
      have := (depth_eq_zero f hn hf hgood hirr).mpr h; omega
    rw [Function.iterate_succ_apply', ← Nat.sub_sub, ← h1, depth_succ f hn hf hgood hirr hne]
    rfl

/-- Pairs along a `sig`-orbit are distinct, so every depth is at most `n - 1`. -/
lemma depth_le (e : (braceletGraph n).E) : depth f p e ≤ n - 1 := by
  let g : Fin (depth f p e + 1) → ZMod n := fun j => ((sig f)^[j] e).1
  have hg : Function.Injective g := by
    intro i j hij
    have hi := depth_iter f hn hf hgood hirr e i (by omega)
    have hj := depth_iter f hn hf hgood hirr e j (by omega)
    have hd : depth f p ((sig f)^[i] e) = depth f p ((sig f)^[j] e) := by
      rw [show (sig f)^[i] e = (((sig f)^[i] e).1, ((sig f)^[i] e).2) from rfl,
        show (sig f)^[j] e = (((sig f)^[j] e).1, ((sig f)^[j] e).2) from rfl]
      simp only [g] at hij
      rw [hij, depth_pair f hn hf hgood hirr]
    ext
    omega
  have := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, ZMod.card] at this
  omega

/-- In a rotation, pairs other than `q = p + k` have depth at most `n - 2`. -/
lemma depth_le_two {k : ZMod n} (hrot : ∀ r, r ≠ p → pr f r = r + k) {r : ZMod n}
    (hr : r ≠ p + k) (c : Bool) : depth f p (r, c) ≤ n - 2 := by
  have hrk : r - k ≠ p := fun h => hr (by rw [← h]; ring)
  have h1 := depth_succ f hn hf hgood hirr (e := (r - k, true)) hrk
  have h2 := depth_le f hn hf hgood hirr (r - k, true)
  have hs : sig f (r - k, true) = (r, (sig f (r - k, true)).2) := by
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    rw [sig_fst f hn hf hgood hrk, hrot _ hrk]; ring
  rw [hs, depth_pair f hn hf hgood hirr r c] at h1
  omega

end Depth

/-! ## The two roots -/

section Roots

variable (f : GraphMap (braceletGraph n))

/-- The coordinates of `f(p, c)` on the pair `q = p + k`. -/
def qco (p k : ZMod n) (c c' : Bool) : ℤ := f.signedMatrix (p, c) (p + k, c')

/-- The cycle `a₀ + a₁ + ⋯ + aₙ₋₁`. -/
def zA : (braceletGraph n).E → ℤ := fun e => if e.2 then 1 else 0

lemma zA_mem : (zA : (braceletGraph n).E → ℤ) ∈ (braceletGraph n).cycles := by
  show Graph.boundary _ _ = 0
  ext v
  simp only [Graph.boundary, zA, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false, one_mul, zero_mul, add_zero, Pi.zero_apply]
  rw [Finset.sum_sub_distrib]
  simp only [← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

variable (hn : 4 ≤ n) (hf : f.IsHomotopyEquiv) {p : ZMod n}
  (hgood : ∀ r, r ≠ p → (f.emap (r, true)).length = 1 ∧ (f.emap (r, false)).length = 1)
  {k : ZMod n} (hvm : ∀ r, f.vmap r = r + k) (hpr : ∀ r, r ≠ p → pr f r = r + k)

include hvm in
lemma root_path (c : Bool) : (braceletGraph n).IsPath (p + k) (p + k + 1) (f.emap (p, c)) := by
  have h := f.isPath (p, c)
  have e1 : f.vmap ((braceletGraph n).src (p, c)) = p + k := hvm p
  have e2 : f.vmap ((braceletGraph n).tgt (p, c)) = p + k + 1 := by
    rw [hvm]; show p + 1 + k = p + k + 1; ring
  rw [e1, e2] at h
  exact h

include hn hf hgood hpr in
lemma good_avoid {e : (braceletGraph n).E} (he : e.1 ≠ p) (c' : Bool) :
    f.signedMatrix e (p + k, c') = 0 := by
  rw [GraphMap.signedMatrix, emap_good f hn hf hgood he]
  have hl : (lead f e).1.1 = e.1 + k := by
    obtain ⟨r, c⟩ := e
    rw [← hpr r he]; exact sig_fst f hn hf hgood he c
  have hne : (lead f e).1 ≠ (p + k, c') := fun h => he (by
    have := congrArg Prod.fst h; rw [hl] at this; linear_combination this)
  simp only [Graph.signedVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs <;> simp [Ne.symm hne]

include hn hf hgood hpr in
lemma vecMul_q (γ : (braceletGraph n).E → ℤ) (c' : Bool) :
    (γ ᵥ* f.signedMatrix) (p + k, c') =
      γ (p, true) * qco f p k true c' + γ (p, false) * qco f p k false c' := by
  simp only [Matrix.vecMul, dotProduct, qco]
  refine Finset.sum_eq_add_of_mem (p, true) (p, false) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp) fun ⟨r, c⟩ _ ⟨h1, h2⟩ => ?_
  have hr : r ≠ p := by rintro rfl; cases c <;> simp_all
  rw [good_avoid f hn hf hgood hpr (e := (r, c)) hr, mul_zero]

include hn hf hgood hpr in
/-- Surjectivity on `H₁` makes the `q`-coordinates of the two roots unimodular. -/
lemma det_unit : qco f p k true true * qco f p k false false -
    qco f p k true false * qco f p k false true = 1 ∨
    qco f p k true true * qco f p k false false -
    qco f p k true false * qco f p k false true = -1 := by
  obtain ⟨γ1, -, h1⟩ := f.cycles_surjOn hf (zA_mem (n := n))
  obtain ⟨γ2, -, h2⟩ := f.cycles_surjOn hf (bigon_mem (p + k))
  have e1 := congrFun h1 (p + k, true)
  have e2 := congrFun h1 (p + k, false)
  have e3 := congrFun h2 (p + k, true)
  have e4 := congrFun h2 (p + k, false)
  simp only at e1 e2 e3 e4
  rw [vecMul_q f hn hf hgood hpr] at e1 e2 e3 e4
  simp only [zA, bigon_apply, ite_true, Bool.false_eq_true, ite_false] at e1 e2 e3 e4
  have key : (γ1 (p, true) * γ2 (p, false) - γ1 (p, false) * γ2 (p, true)) *
      (qco f p k true true * qco f p k false false -
        qco f p k true false * qco f p k false true) = -1 := by
    linear_combination (γ2 (p, true) * qco f p k true false +
      γ2 (p, false) * qco f p k false false) * e1 + e4 -
      (γ2 (p, true) * qco f p k true true + γ2 (p, false) * qco f p k false true) * e2
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' key with h | h
  · exact Or.inr h.2
  · exact Or.inl h.2

include hn hvm in
/-- A root image of length at most `4` winds once, or runs backwards and is shorter than `n`. -/
lemma root_wind (c : Bool) (hl : (f.emap (p, c)).length ≤ 4) :
    wind (f.emap (p, c)) = 1 ∨
      ((∀ a ∈ f.emap (p, c), a.2 = false) ∧ (f.emap (p, c)).length < n) := by
  have hw := wind_path (root_path f (p := p) hvm c)
  have hb := wind_bound (f.emap (p, c))
  have hd : (n : ℤ) ∣ wind (f.emap (p, c)) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hw]; ring
  obtain ⟨t, ht⟩ := hd
  have hn4 : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have t1 : t < 1 := by
    by_contra h
    have h : 1 ≤ t := not_lt.mp h
    have : (n : ℤ) * t ≥ n := by nlinarith
    omega
  have t2 : -2 < t := by
    by_contra h
    have h : t ≤ -2 := not_lt.mp h
    have : (n : ℤ) * t ≤ -2 * n := by nlinarith
    omega
  obtain rfl | rfl : t = -1 ∨ t = 0 := by omega
  · right
    have hlen : ((f.emap (p, c)).length : ℤ) = n - 1 := by omega
    refine ⟨neg_of_wind (by omega), by omega⟩
  · left; omega

include hn hf hgood hvm hpr in
/-- The two roots: one maps to a single letter `y` of `q`, the other to `x c d̄`, `c̄ d x` or
`y x̄ y`, where `x` is the other edge of `q`. -/
lemma roots_shape
    (hp4 : 4 ≤ (f.emap (p, true)).length + (f.emap (p, false)).length)
    (hp5 : (f.emap (p, true)).length + (f.emap (p, false)).length ≤ 5) :
    ∃ c c0 : Bool, f.emap (p, c) = [((p + k, c0), true)] ∧
      ((∃ e, f.emap (p, !c) =
          [((p + k, !c0), true), ((p + k + 1, e), true), ((p + k + 1, !e), false)]) ∨
        (∃ e, f.emap (p, !c) =
          [((p + k - 1, e), false), ((p + k - 1, !e), true), ((p + k, !c0), true)]) ∨
        f.emap (p, !c) = [((p + k, c0), true), ((p + k, !c0), false), ((p + k, c0), true)]) := by
  have l1 := length_pos f (p, true)
  have l2 := length_pos f (p, false)
  have hdet := det_unit f hn hf hgood hpr
  -- a backward root avoids `q`, which kills the determinant
  have hwind : ∀ c, wind (f.emap (p, c)) = 1 := by
    intro c
    rcases root_wind f hn (p := p) hvm c (by cases c <;> omega) with h | ⟨hneg, hlt⟩
    · exact h
    · exfalso
      have z1 := neg_path_avoid (root_path f (p := p) hvm c) hneg hlt true
      have z2 := neg_path_avoid (root_path f (p := p) hvm c) hneg hlt false
      have q1 : qco f p k c true = 0 := z1
      have q2 : qco f p k c false = 0 := z2
      cases c <;> rw [q1, q2] at hdet <;> simp at hdet
  have odd : ∀ c, (f.emap (p, c)).length % 2 = 1 := by
    intro c
    have := (wind_bound (f.emap (p, c))).2.2
    rw [hwind c] at this
    omega
  have o1 := odd true
  have o2 := odd false
  -- one root has length `1`, the other length `3`
  obtain ⟨c, hc1, hc3⟩ : ∃ c, (f.emap (p, c)).length = 1 ∧ (f.emap (p, !c)).length = 3 := by
    by_cases h : (f.emap (p, true)).length = 1
    · exact ⟨true, h, by simp; omega⟩
    · exact ⟨false, by omega, by simp; omega⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hc1
  have hpa := root_path f (p := p) hvm c
  rw [ha] at hpa
  obtain ⟨c0, rfl⟩ := single_path (by omega) hpa
  refine ⟨c, c0, ha, ?_⟩
  have hq1 : p + k + 1 ≠ p + k := fun h => one_ne_zero' (n := n) (by omega)
    (by linear_combination h)
  have hq2 : p + k - 1 ≠ p + k := fun h => one_ne_zero' (n := n) (by omega)
    (by linear_combination -h)
  -- the determinant in terms of the long root
  have hsingle : ∀ c', qco f p k c c' = if c' = c0 then 1 else 0 := by
    intro c'
    simp only [qco, GraphMap.signedMatrix, ha, Graph.signedVec, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ite_true, Pi.single_apply, Prod.mk.injEq, true_and]
  have hdet' : qco f p k (!c) (!c0) = 1 ∨ qco f p k (!c) (!c0) = -1 := by
    cases c <;> cases c0 <;> simp only [Bool.not_true, Bool.not_false] at hsingle ⊢ <;>
      simp [hsingle] at hdet <;> omega
  have hlong : ∀ l, f.emap (p, !c) = l →
      qco f p k (!c) (!c0) = (braceletGraph n).signedVec l (p + k, !c0) := by
    intro l hl; simp only [qco, GraphMap.signedMatrix, hl]
  rcases three_path (root_path f (p := p) hvm (!c)) hc3 (hwind _) (f.isReduced _) with
    ⟨d, e, h⟩ | ⟨d, e, h⟩ | ⟨d, h⟩
  · left
    refine ⟨e, ?_⟩
    have hd : d = !c0 := by
      rw [hlong _ h] at hdet'
      cases d <;> cases c0 <;> simp [Graph.signedVec, hq1] at hdet' ⊢
    rwa [hd] at h
  · right; left
    refine ⟨e, ?_⟩
    have hd : d = !c0 := by
      rw [hlong _ h] at hdet'
      cases d <;> cases c0 <;> simp [Graph.signedVec, hq2] at hdet' ⊢
    rwa [hd] at h
  · right; right
    have hd : d = c0 := by
      rw [hlong _ h] at hdet'
      cases d <;> cases c0 <;> simp [Graph.signedVec] at hdet' ⊢
    rwa [hd] at h

end Roots

/-! ## The test vector -/

section TestVector

variable (f : GraphMap (braceletGraph n)) (hn : 4 ≤ n) (hf : f.IsHomotopyEquiv) {p : ZMod n}
  (hgood : ∀ r, r ≠ p → (f.emap (r, true)).length = 1 ∧ (f.emap (r, false)).length = 1)
  (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
  {k : ZMod n} (hvm : ∀ r, f.vmap r = r + k) (hpr : ∀ r, r ≠ p → pr f r = r + k)

lemma row_value (v : (braceletGraph n).E → ℝ) (e : (braceletGraph n).E) :
    ((f.transitionMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ v) e = ((f.emap e).map fun a => v a.1).sum := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, GraphMap.transitionMatrix]
  exact Bouquet.sum_countP_mul _ _

omit [NeZero n] in
include hn in
/-- `μ² ≤ 2` and `(μ + 1)² < 5` for `n ≥ 4`. -/
lemma root_small : root n ^ 2 ≤ 2 ∧ (root n + 1) ^ 2 < 5 := by
  obtain ⟨h1, h⟩ := root_spec (by omega : 3 ≤ n)
  set μ := root n
  have h4 : μ ^ 4 ≤ μ + 1 := h ▸ pow_le_pow_right₀ h1.le hn
  refine ⟨by nlinarith, ?_⟩
  by_contra hc
  have hc : 4 ≤ μ ^ 2 + 2 * μ := by nlinarith
  have a1 : (309 / 250 : ℝ) ≤ μ := by nlinarith
  have a3 : (309 / 250 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) a1 3
  have a4 : 309 / 250 * ((309 / 250 : ℝ) ^ 3 - 1) ≤ μ * (μ ^ 3 - 1) :=
    mul_le_mul a1 (by linarith) (by norm_num) (by linarith)
  have : μ ^ 4 = μ * μ ^ 3 := by ring
  norm_num at a4
  nlinarith

include hn hf hgood hirr hvm hpr in
/-- **The test vector** `v e = U(tip e) / μ^(depth e)` is subinvariant. -/
theorem root_le_perronRoot
    (hp4 : 4 ≤ (f.emap (p, true)).length + (f.emap (p, false)).length)
    (hp5 : (f.emap (p, true)).length + (f.emap (p, false)).length ≤ 5) :
    root n ≤ perronRoot f.transitionMatrix hirr := by
  obtain ⟨hμ1, hμ⟩ := root_spec (by omega : 3 ≤ n)
  obtain ⟨hsq, -⟩ := root_small hn
  set μ := root n
  have hμ0 : 0 < μ := by linarith
  obtain ⟨c, c0, hsingle, hshape⟩ := roots_shape f hn hf hgood hvm hpr hp4 hp5
  -- tips
  have tip_cases : ∀ e, tip f p e = (p, c) ∨ tip f p e = (p, !c) := by
    intro e
    have h := tip_fst f hn hf hgood hirr e
    have h2 : (tip f p e).2 = c ∨ (tip f p e).2 = !c := by
      cases (tip f p e).2 <;> cases c <;> simp
    rcases h2 with h2 | h2
    · exact Or.inl (Prod.ext h h2)
    · exact Or.inr (Prod.ext h h2)
  have hc_ne : ((p, c) : (braceletGraph n).E) ≠ (p, !c) := by simp
  have tip_y : tip f p (p + k, c0) = (p, !c) := by
    rcases tip_cases (p + k, c0) with h | h
    · exfalso
      refine not_closed f hirr {e | tip f p e = (p, c)} ?_ (a := (p, c)) (b := (p, !c))
        (tip_root f hn hf hgood hirr (e := (p, c)) rfl)
        (by show ¬tip f p (p, !c) = (p, c)
            rw [tip_root f hn hf hgood hirr (e := (p, !c)) rfl]; exact hc_ne.symm)
      rintro e (he : tip f p e = (p, c)) e' he'
      show tip f p e' = (p, c)
      by_cases hep : e.1 = p
      · rw [tip_root f hn hf hgood hirr hep] at he
        subst he
        rw [trans_single f hsingle he']
        exact h
      · rw [trans_good f hn hf hgood hep he', ← tip_succ f hn hf hgood hirr hep]
        exact he
    · exact h
  have tip_x : tip f p (p + k, !c0) = (p, c) := by
    have := (pair_depth f hn hf hgood hirr _ (p + k) c0 rfl).2
    rw [tip_y] at this
    rcases tip_cases (p + k, !c0) with h | h
    · exact h
    · exact absurd h.symm this
  -- the weights
  let U : (braceletGraph n).E → ℝ := fun t => if t = (p, c) then 1 else μ + 1
  have hU : ∀ e, 0 < U (tip f p e) := fun e => by simp only [U]; split_ifs <;> linarith
  have hUpair : ∀ r b, U (tip f p (r, b)) + U (tip f p (r, !b)) = μ + 2 := by
    intro r b
    have hne := (pair_depth f hn hf hgood hirr _ r b rfl).2
    rcases tip_cases (r, b) with h | h <;> rcases tip_cases (r, !b) with h' | h' <;>
      rw [h, h'] at hne ⊢ <;> simp_all [U] <;> ring
  let v : (braceletGraph n).E → ℝ := fun e => U (tip f p e) / μ ^ depth f p e
  have hv : ∀ e, 0 < v e := fun e => div_pos (hU e) (pow_pos hμ0 _)
  -- powers
  set P := μ ^ (n - 1)
  have hP0 : 0 < P := pow_pos hμ0 _
  have hP : μ * P = μ + 1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega), hμ]
  have hpowP : ∀ e, μ ^ depth f p e ≤ P := fun e =>
    pow_le_pow_right₀ hμ1.le (depth_le f hn hf hgood hirr e)
  have hP2 : μ * μ ^ (n - 2) = P := by
    rw [← pow_succ']; congr 1; omega
  have hpow2 : ∀ r b, r ≠ p + k → μ ^ depth f p (r, b) ≤ μ ^ (n - 2) := fun r b hr =>
    pow_le_pow_right₀ hμ1.le (depth_le_two f hn hf hgood hirr hpr hr b)
  have lower : ∀ e (a : ℝ), 0 ≤ a → a / P ≤ a / μ ^ depth f p e := fun e a ha =>
    div_le_div_of_nonneg_left ha (pow_pos hμ0 _) (hpowP e)
  have hv_y : μ ≤ v (p + k, c0) := by
    have : U (tip f p (p + k, c0)) = μ + 1 := by simp [U, tip_y, hc_ne.symm]
    simp only [v, this]
    calc μ = (μ + 1) / P := by rw [← hP]; field_simp
      _ ≤ _ := lower _ _ (by linarith)
  have hv_x : 1 / P ≤ v (p + k, !c0) := by
    have : U (tip f p (p + k, !c0)) = 1 := by simp [U, tip_x]
    simp only [v, this]
    exact lower _ _ zero_le_one
  -- a pair other than `q`
  have hv_pair : ∀ r b, r ≠ p + k → μ * (μ + 2) / P ≤ v (r, b) + v (r, !b) := by
    intro r b hr
    simp only [v]
    rw [depth_pair f hn hf hgood hirr r b (!b), ← add_div, hUpair]
    calc μ * (μ + 2) / P = (μ + 2) / μ ^ (n - 2) := by
          rw [← hP2]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (pow_pos hμ0 _) (hpow2 r b hr)
  have hq1 : p + k + 1 ≠ p + k := fun h => one_ne_zero' (n := n) (by omega)
    (by linear_combination h)
  have hq2 : p + k - 1 ≠ p + k := fun h => one_ne_zero' (n := n) (by omega)
    (by linear_combination -h)
  refine le_perronRoot_of_le_mulVec _ hirr v μ (fun e => (hv e).le) (p, c) (hv _) fun e => ?_
  rw [row_value]
  obtain ⟨r, b⟩ := e
  by_cases hr : r = p
  · subst hr
    by_cases hb : b = c
    · -- the single root
      subst hb
      have : v (r, b) = 1 := by
        simp [v, U, tip_root f hn hf hgood hirr (e := (r, b)) rfl,
          (depth_eq_zero f hn hf hgood hirr (e := (r, b))).mpr rfl]
      rw [this, hsingle]
      simpa using hv_y
    · -- the long root
      have hb' : b = !c := by cases b <;> cases c <;> simp_all
      subst hb'
      have : v (r, !c) = μ + 1 := by
        simp [v, U, tip_root f hn hf hgood hirr (e := (r, !c)) rfl,
          (depth_eq_zero f hn hf hgood hirr (e := (r, !c))).mpr rfl, hc_ne.symm]
      rw [this]
      have key : μ * (μ + 1) = (1 + μ * (μ + 2)) / P := by
        field_simp; nlinarith [hP]
      rcases hshape with ⟨e, h⟩ | ⟨e, h⟩ | h
      · rw [h]
        have := hv_pair (r + k + 1) e hq1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [key, add_div]
        linarith
      · rw [h]
        have := hv_pair (r + k - 1) e hq2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [key, add_div]
        linarith
      · rw [h]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1P : 1 / P = μ / (μ + 1) := by
          rw [← hP]; field_simp
        have : μ * (μ + 1) ≤ 2 * μ + μ / (μ + 1) := by
          have h3 : μ * (μ - 1) ≤ μ / (μ + 1) := by
            rw [le_div_iff₀ (by linarith)]; nlinarith
          nlinarith [h3]
        linarith [hv_x, hv_y, h1P]
  · -- a good row is exact
    have he := emap_good f hn hf hgood (e := (r, b)) hr
    rw [he]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    show μ * v (r, b) ≤ v (sig f (r, b))
    simp only [v]
    rw [tip_succ f hn hf hgood hirr hr, depth_succ f hn hf hgood hirr hr, pow_succ]
    rw [mul_div_assoc', mul_comm (μ ^ _) μ, mul_div_mul_left _ _ hμ0.ne']

end TestVector

/-! ## The lower bound -/

/-- **Lower bound.** For `n ≥ 4`, every irreducible train track map of the `n`-bracelet has
stretch factor at least `root n`, the root `> 1` of `xⁿ - x - 1`. -/
theorem bracelet_lower (hn : 4 ≤ n) (f : GraphMap (braceletGraph n))
    (hf : f.IsIrreducibleTrainTrack) : root n ≤ f.stretchFactor hf := by
  obtain ⟨hμ1, hμ⟩ := root_spec (by omega : 3 ≤ n)
  have hcard : Fintype.card (braceletGraph n).E = 2 * n := by
    simp [ZMod.card, mul_comm]
  by_cases hS : 2 * n + 4 ≤ matrixEntrySum f.transitionMatrix
  · -- Ham–Song: `λ^(2n) ≥ 5 > (μ + 1)² = μ^(2n)`
    have hHS := Ham_Song f.transitionMatrix hf.irreducible
    rw [hcard] at hHS
    have hexp := hf.expanding
    rw [GraphMap.stretchFactor]
    set l := perronRoot f.transitionMatrix hf.irreducible
    by_contra hlt
    have hlt : l < root n := lt_of_not_ge hlt
    have hpow : l ^ (2 * n) < root n ^ (2 * n) := pow_lt_pow_left₀ hlt (by linarith) (by omega)
    have hμn : root n ^ (2 * n) = (root n + 1) ^ 2 := by rw [mul_comm, pow_mul, hμ]
    have h5 := (root_small hn).2
    have hS' : (2 * n + 4 : ℝ) ≤ matrixEntrySum f.transitionMatrix := by exact_mod_cast hS
    push_cast at hHS
    linarith
  · have hlo := card_succ_le_entrySum f.transitionMatrix hf.irreducible hf.expanding
    rw [hcard] at hlo
    obtain ⟨p, hp4, hp5, hgood⟩ := unique_bad f hn hlo (by omega)
    obtain ⟨k, hvm, hrot⟩ := rotation f hn hf.homotopyEquiv hgood hf.irreducible
    exact root_le_perronRoot f hn hf.homotopyEquiv hgood hf.irreducible hvm
      (fun r hr => (hrot r hr).2) hp4 hp5

end Bracelet
