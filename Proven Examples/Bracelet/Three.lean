import «Proven Examples».Bracelet.Upper
import «Proven Examples».Tetrahedron

open Matrix TrainTrack

/-!
# The 3-bracelet (Lean 4)

The 3-bracelet `0-1 0-1 1-2 1-2 2-0 2-0` is `braceletGraph 3`: the triangle with every edge doubled,
rank `4`. Its minimal stretch factor is `root3 ≈ 1.2786`, the root `> 1` of `x⁶ - x³ - x - 1`. That
is smaller than the root `≈ 1.3247` of `x³ - x - 1` that the larger bracelets follow.

## The optimal map

The vertices reflect, `i ↦ -i`. With `aᵢ = (i, true)`, `bᵢ = (i, false)`:

    a₀ ↦ ā₂     a₁ ↦ b̄₁     a₂ ↦ b̄₀     b₀ ↦ b̄₂     b₁ ↦ a₂ a₀     b₂ ↦ a₁ a₂

It has an explicit inverse, its legal turns are closed under `Df`, its transition graph has the
Hamiltonian cycle `a₀ → a₂ → b₀ → b₂ → a₁ → b₁ → a₀`, and its Perron eigenvector is
`(λ², λ + 1, λ³, λ⁴, λ² + λ, λ⁵)`.

## The lower bound

As for `K₄` (`Tetrahedron.lean`): the entry sum is at least `7`, and Ham–Song settles entry sum
`≥ 10` (`λ⁶ ≥ 5 > root3⁶`). The maps with entry sum `≤ 9` are enumerated by one kernel
computation per vertex map (`decide +kernel`). Each candidate is certified by one of:

* some edge is crossed by no image, or a closed proper edge set exists (reducible);
* entry sum `≤ 6` (not expanding);
* an integer vector `v = (1 + M)⁸ 1` with `M v ≥ 1.279 v` (`1.279 > root3`);
* a cycle `z` with an odd entry whose image `z A` is even: the signed matrix `A` is then not
  invertible on `H₁`, so the map is not a homotopy equivalence;
* a backtracking iterate `f^k(e)`, `k ≤ 4` (not a train track);
* an exact vector over `ℕ[root3]` with `M v ≥ root3 · v` coefficientwise, using
  `λ⁶ = λ³ + λ + 1` (one of the `48` Perron eigenvectors of the optimal maps, `eigTable`).

The homotopy-equivalence certificate is needed: `48` irreducible train track maps with entry
sum `8` stretch by `2^(1/3) ≈ 1.2599 < root3`, for example `a₀ ↦ a₁ b̄₁ a₁`, and none of them is a
homotopy equivalence (`det = -2` on `H₁`).
-/

namespace Bracelet

/-- The 3-bracelet's edges `ZMod 3 × Bool` and letters. -/
abbrev E3 := (braceletGraph 3).E
abbrev L3 := (braceletGraph 3).Letter

/-! ## The stretch factor `root3` -/

section Root3

/-- The positive root of `x⁶ - x³ - x - 1`. -/
noncomputable def root3 : ℝ := Bouquet.posRoot (fun x => x ^ 6 - x ^ 3 - x - 1)

lemma poly3_strict {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ 6 - x ^ 3 - x - 1 < y ^ 6 - y ^ 3 - y - 1 := by
  have hy : 1 ≤ y := hx.trans hxy.le
  have e3 : y ^ 3 - x ^ 3 - 3 * (y - x) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 3) := by ring
  have h3 : 3 * (y - x) ≤ y ^ 3 - x ^ 3 := by
    have : 0 ≤ (y - x) * (y ^ 2 + x * y + x ^ 2 - 3) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy
  have e6 : (y ^ 6 - y ^ 3 - y - 1) - (x ^ 6 - x ^ 3 - x - 1) =
      (y ^ 3 - x ^ 3) * (y ^ 3 + x ^ 3 - 1) - (y - x) := by ring
  have : y ^ 3 - x ^ 3 ≤ (y ^ 3 - x ^ 3) * (y ^ 3 + x ^ 3 - 1) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  linarith

lemma root3_spec : 1 < root3 ∧ root3 ^ 6 = root3 ^ 3 + root3 + 1 := by
  obtain ⟨r, hr, hr0⟩ := Barbell.exists_root_Icc (p := fun x : ℝ => x ^ 6 - x ^ 3 - x - 1)
    (by fun_prop) (by norm_num) (by norm_num)
  have one_lt : ∀ x : ℝ, 0 < x → x ^ 6 - x ^ 3 - x - 1 = 0 → 1 < x := by
    intro x hx h
    by_contra hle
    push Not at hle
    have : x ^ 6 ≤ 1 := pow_le_one₀ hx.le hle
    have : 0 ≤ x ^ 3 := by positivity
    linarith
  have huniq : ∀ x : ℝ, 0 < x → x ^ 6 - x ^ 3 - x - 1 = 0 → x = r := by
    intro x hx h
    have hx1 := one_lt x hx h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := poly3_strict hx1.le hlt; linarith
    · have := poly3_strict hr.le hlt; linarith
  rw [root3, Barbell.posRoot_eq (p := fun x : ℝ => x ^ 6 - x ^ 3 - x - 1) (by linarith) hr0 huniq]
  exact ⟨hr, by linarith⟩

lemma root3_lt : root3 < 12790 / 10000 := by
  obtain ⟨h1, h⟩ := root3_spec
  by_contra hle
  push Not at hle
  have := poly3_strict (x := 12790 / 10000) (by norm_num) (lt_of_le_of_ne hle fun e => by
    rw [← e] at h; norm_num at h)
  norm_num at this
  linarith

lemma root3_pow_six_lt : root3 ^ 6 < 5 := by
  obtain ⟨h1, h⟩ := root3_spec
  have hl := root3_lt
  have : root3 ^ 3 < (12790 / 10000) ^ 3 := pow_lt_pow_left₀ hl (by linarith) (by norm_num)
  norm_num at this
  linarith

end Root3

/-! ## Finite data on the 3-bracelet -/

section Data

/-- The six edges in the order `a₀ a₁ a₂ b₀ b₁ b₂`. -/
def allE : List E3 := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]

lemma mem_allE : ∀ e : E3, e ∈ allE := by decide

/-- To prove a statement for every edge, prove it for the six listed edges. -/
lemma forall_E3 {P : E3 → Prop} (h : P (0, true) ∧ P (1, true) ∧ P (2, true) ∧ P (0, false) ∧
    P (1, false) ∧ P (2, false)) : ∀ e, P e := by
  have h' : ∀ e ∈ allE, P e := by
    simpa only [allE, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
      and_true] using h
  exact fun e => h' e (mem_allE e)

lemma allE_nodup : allE.Nodup := by decide

/-- The position of an edge in `allE`. -/
def eidx (e : E3) : ℕ := e.1.val + if e.2 then 0 else 3

@[simp] lemma val_zero3 : (0 : ZMod 3).val = 0 := rfl
@[simp] lemma val_one3 : (1 : ZMod 3).val = 1 := rfl
@[simp] lemma val_two3 : (2 : ZMod 3).val = 2 := rfl

lemma sum_allE {M : Type*} [AddCommMonoid M] (f : E3 → M) : (allE.map f).sum = ∑ e, f e := by
  rw [← List.sum_toFinset _ allE_nodup]
  congr 1
  ext e
  simp [mem_allE]

/-- Letters are reduced pairs: consecutive letters are not inverse. -/
def redRel3 (a b : L3) : Bool := decide (a.1 = b.1 → a.2 = b.2)

lemma isReduced_of_chainB3 (l : List L3) (h : chainB redRel3 l = true) :
    FreeGroup.IsReduced l :=
  (isChain_of_chainB redRel3 l h).imp fun _ _ hab => of_decide_eq_true hab

lemma chainB_of_isReduced3 (l : List L3) (h : FreeGroup.IsReduced l) :
    chainB redRel3 l = true :=
  chainB_of_isChain redRel3 l (List.IsChain.imp (fun _ _ hab => decide_eq_true hab) h)

end Data

/-! ## The optimal map -/

section Optimal

/-- The images `a₀ ↦ ā₂, a₁ ↦ b̄₁, a₂ ↦ b̄₀, b₀ ↦ b̄₂, b₁ ↦ a₂ a₀, b₂ ↦ a₁ a₂`. -/
def optImg (e : E3) : List L3 :=
  [[((2, true), false)], [((1, false), false)], [((0, false), false)], [((2, false), false)],
   [((2, true), true), ((0, true), true)], [((1, true), true), ((2, true), true)]].getD (eidx e) []

/-- The inverse: `a₀ ↦ a₀ b₁, a₁ ↦ b₂ a₀, a₂ ↦ ā₀, b₀ ↦ ā₂, b₁ ↦ ā₁, b₂ ↦ b̄₀`. -/
def optInvImg (e : E3) : List L3 :=
  [[((0, true), true), ((1, false), true)], [((2, false), true), ((0, true), true)],
   [((0, true), false)], [((2, true), false)], [((1, true), false)],
   [((0, false), false)]].getD (eidx e) []

theorem optImg_path : ∀ e : E3,
    (braceletGraph 3).IsPath (-(braceletGraph 3).src e) (-(braceletGraph 3).tgt e) (optImg e) := by
  decide +kernel
theorem optImg_ne_nil : ∀ e : E3, optImg e ≠ [] := by decide +kernel
theorem optImg_chain : ∀ e : E3, chainB redRel3 (optImg e) = true := by decide +kernel
theorem optInvImg_path : ∀ e : E3,
    (braceletGraph 3).IsPath (-(braceletGraph 3).src e) (-(braceletGraph 3).tgt e)
      (optInvImg e) := by
  decide +kernel
theorem optInvImg_ne_nil : ∀ e : E3, optInvImg e ≠ [] := by decide +kernel
theorem optInvImg_chain : ∀ e : E3, chainB redRel3 (optInvImg e) = true := by decide +kernel

/-- The optimal map of the 3-bracelet. -/
def opt3 : GraphMap (braceletGraph 3) where
  vmap v := -v
  emap := optImg
  isPath := optImg_path
  ne_nil := optImg_ne_nil
  isReduced e := isReduced_of_chainB3 _ (optImg_chain e)

/-- Its homotopy inverse. -/
def opt3Inv : GraphMap (braceletGraph 3) where
  vmap v := -v
  emap := optInvImg
  isPath := optInvImg_path
  ne_nil := optInvImg_ne_nil
  isReduced e := isReduced_of_chainB3 _ (optInvImg_chain e)

theorem opt3_inv_gf : ∀ e : E3,
    FreeGroup.reduce (opt3Inv.mapPath (opt3.emap e)) = [(e, true)] := by decide +kernel

theorem opt3_inv_fg : ∀ e : E3,
    FreeGroup.reduce (opt3.mapPath (opt3Inv.emap e)) = [(e, true)] := by decide +kernel

lemma comp_aux3 (f g : GraphMap (braceletGraph 3)) (e : E3)
    (h : FreeGroup.reduce (g.mapPath (f.emap e)) = [(e, true)]) :
    g.freeHom (f.freeHom (FreeGroup.of e)) = FreeGroup.of e := by
  have h1 : f.freeHom (FreeGroup.of e) = FreeGroup.mk (f.emap e) := by
    simp only [GraphMap.freeHom, FreeGroup.lift_apply_of]
  have h2 : FreeGroup.mk (g.mapPath (f.emap e)) = FreeGroup.of e := by
    calc FreeGroup.mk (g.mapPath (f.emap e))
        = FreeGroup.mk (FreeGroup.reduce (g.mapPath (f.emap e))) := by
          rw [FreeGroup.reduce.self]
      _ = FreeGroup.of e := by rw [h]; rfl
  rw [h1, ← GraphMap.mk_mapPath]
  exact h2

lemma inv_comp3 (f g : GraphMap (braceletGraph 3))
    (h : ∀ e : E3, FreeGroup.reduce (g.mapPath (f.emap e)) = [(e, true)])
    (x : FreeGroup E3) : g.freeHom (f.freeHom x) = x := by
  have hcomp : g.freeHom.comp f.freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro e
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    exact comp_aux3 f g e (h e)
  simpa using DFunLike.congr_fun hcomp x

theorem opt3_isHomotopyEquiv : opt3.IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse opt3 opt3Inv (fun v => neg_neg v)
    (inv_comp3 _ _ opt3_inv_gf) (inv_comp3 _ _ opt3_inv_fg)

/-! ### Train track: twelve legal turns closed under `Df` -/

def turns3 : List (L3 × L3) :=
  [(((0, true), true), ((0, false), false)), (((1, true), false), ((0, true), false)),
   (((1, true), true), ((2, true), true)), (((2, true), false), ((2, false), true)),
   (((2, true), true), ((0, true), true)), (((2, true), true), ((2, false), false)),
   (((0, false), false), ((2, true), false)), (((0, false), true), ((1, true), true)),
   (((1, false), false), ((0, false), false)), (((1, false), true), ((2, true), true)),
   (((2, false), false), ((1, false), false)), (((2, false), true), ((0, false), true))]

/-- A turn, or the reverse of one. -/
def turnB (x y : L3) : Bool :=
  decide ((x, y) ∈ turns3) || decide (((y.1, !y.2), (x.1, !x.2)) ∈ turns3)

abbrev TurnR (x y : L3) : Prop := turnB x y = true

def optDF (a : L3) : L3 := (opt3.letterImage a).headD a
def optDL (a : L3) : L3 := (opt3.letterImage a).getLastD a

theorem turn_reduced : ∀ x y : L3, TurnR x y → (x.1 = y.1 → x.2 = y.2) := by decide +kernel

theorem turn_closed : ∀ x y : L3, TurnR x y → TurnR (optDL x) (optDF y) := by decide +kernel

theorem opt_head : ∀ a : L3, (opt3.letterImage a).head? = some (optDF a) := by decide +kernel

theorem opt_last : ∀ a : L3, (opt3.letterImage a).getLast? = some (optDL a) := by decide +kernel

theorem opt_letterImage_ne_nil : ∀ a : L3, opt3.letterImage a ≠ [] := by decide +kernel

theorem opt_letterImage_chain : ∀ a : L3, chainB turnB (opt3.letterImage a) = true := by
  decide +kernel

lemma opt_letterImage (a : L3) :
    (opt3.letterImage a).IsChain TurnR ∧
      (∀ y ∈ (opt3.letterImage a).head?, y = optDF a) ∧
      (∀ y ∈ (opt3.letterImage a).getLast?, y = optDL a) ∧
      opt3.letterImage a ≠ [] := by
  refine ⟨isChain_of_chainB turnB _ (opt_letterImage_chain a), ?_, ?_, opt_letterImage_ne_nil a⟩
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [opt_head] at h
    exact (Option.some.inj h).symm
  · intro y hy
    have h := Option.mem_def.mp hy
    rw [opt_last] at h
    exact (Option.some.inj h).symm

lemma opt_mapPath_isChain :
    ∀ l : List L3, l.IsChain TurnR → (opt3.mapPath l).IsChain TurnR
  | [], _ => by simp [GraphMap.mapPath_nil]
  | [a], _ => by
    rw [GraphMap.mapPath_cons, GraphMap.mapPath_nil, List.append_nil]
    exact (opt_letterImage a).1
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := opt_mapPath_isChain (b :: l) h.2
    rw [GraphMap.mapPath_cons]
    refine List.isChain_append.mpr ⟨(opt_letterImage a).1, ih, ?_⟩
    intro x hx y hy
    rw [GraphMap.mapPath_cons,
      List.head?_append_of_ne_nil _ (opt_letterImage b).2.2.2] at hy
    rw [(opt_letterImage a).2.2.1 x hx, (opt_letterImage b).2.1 y hy]
    exact turn_closed a b h.1

theorem opt3_isTrainTrack : opt3.IsTrainTrack := by
  have hchain : ∀ k e, (opt3.iterate k e).IsChain TurnR := by
    intro k e
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih =>
      rw [GraphMap.iterate_succ]
      exact opt_mapPath_isChain _ ih
  intro k e
  exact (hchain k e).imp fun a b h hab => turn_reduced a b h hab

/-! ### Irreducible, with Perron root `root3` -/

/-- The Hamiltonian cycle `a₀ → a₂ → b₀ → b₂ → a₁ → b₁ → a₀`. -/
def nxt (e : E3) : E3 :=
  [((2, true) : E3), (1, false), (0, false), (2, false), (0, true), (1, true)].getD (eidx e) e

lemma opt3_step : ∀ e : E3, 0 < opt3.transitionMatrix e (nxt e) := by decide +kernel

lemma opt3_pow_pos (k : ℕ) (i : E3) :
    0 < (opt3.transitionMatrix ^ (k + 1)) i (nxt^[k + 1] i) := by
  induction k with
  | zero => simpa using opt3_step i
  | succ k ih =>
    have h1 : 0 < (opt3.transitionMatrix ^ 1) (nxt^[k + 1] i) (nxt^[k + 1 + 1] i) := by
      rw [pow_one, Function.iterate_succ_apply' _ (k + 1)]
      exact opt3_step _
    exact pos_pow_add _ ih h1

lemma nxt_reach : ∀ i j : E3, ∃ k < 6, nxt^[k + 1] i = j := by decide +kernel

theorem opt3_irreducible : (opt3.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  refine (isIrreducible_nat_iff _).mpr fun i j => ?_
  obtain ⟨k, -, hk⟩ := nxt_reach i j
  exact ⟨k + 1, k.succ_pos, hk ▸ opt3_pow_pos k i⟩

/-- The eigenvector `(λ², λ + 1, λ³, λ⁴, λ² + λ, λ⁵)`. -/
theorem opt3_perronRoot : perronRoot opt3.transitionMatrix opt3_irreducible = root3 := by
  obtain ⟨h1, h⟩ := root3_spec
  set r := root3
  have hr0 : 0 < r := by linarith
  let v : E3 → ℝ := fun e => [r ^ 2, r + 1, r ^ 3, r ^ 4, r ^ 2 + r, r ^ 5].getD (eidx e) 0
  refine (perronRoot_unique _ _ v r (fun x => ?_) (fun h0 => ?_) (funext fun x => ?_)).symm
  · revert x
    refine forall_E3 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [v, eidx] <;>
      nlinarith [pow_pos hr0 2, pow_pos hr0 3, pow_pos hr0 4, pow_pos hr0 5]
  · have := congrFun h0 (0, true); simp [v, eidx] at this; linarith
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ y, (opt3.transitionMatrix x y : ℝ) * v y = r * v x
    simp only [GraphMap.transitionMatrix, Bouquet.sum_countP_mul]
    revert x
    refine forall_E3 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [opt3, optImg, v, eidx] <;>
      first | ring1 | linear_combination (-1 : ℝ) * h

theorem opt3_irreducibleTrainTrack : opt3.IsIrreducibleTrainTrack where
  homotopyEquiv := opt3_isHomotopyEquiv
  trainTrack := opt3_isTrainTrack
  irreducible := opt3_irreducible
  expanding := by rw [opt3_perronRoot]; exact root3_spec.1

end Optimal


/-! ## The lower bound: a kernel-checked enumeration -/

section Search

/-! ### Edge paths -/

/-- All twelve letters. -/
def allL3 : List L3 := allE.flatMap fun e => [(e, true), (e, false)]

lemma mem_allL3 : ∀ a : L3, a ∈ allL3 := by decide

/-- All edge paths of length `n` starting at `u`. -/
def walks3 : ZMod 3 → ℕ → List (List L3)
  | _, 0 => [[]]
  | u, n + 1 => (allL3.filter fun a => (braceletGraph 3).start a = u).flatMap fun a =>
      (walks3 ((braceletGraph 3).finish a) n).map (a :: ·)

lemma mem_walks3 : ∀ (l : List L3) (u w : ZMod 3),
    (braceletGraph 3).IsPath u w l → l ∈ walks3 u l.length
  | [], u, w, _ => by simp [walks3]
  | a :: l, u, w, h => by
    rw [Graph.isPath_cons] at h
    simp only [walks3, List.length_cons, List.mem_flatMap, List.mem_filter, List.mem_map]
    exact ⟨a, ⟨mem_allL3 a, decide_eq_true h.1⟩, l, mem_walks3 l _ w h.2, rfl⟩

/-- All reduced edge paths of length `1 … 4`, indexed as `pathTable[u][w][n - 1]` (generated,
then checked against `walks3` by `ptab3_complete`). -/
def pathTable : List (List (List (List (List L3)))) := [
  [
    [
      [],
      [[((0, true), true), ((0, false), false)],
       [((2, true), false), ((2, false), true)],
       [((0, false), true), ((0, true), false)],
       [((2, false), false), ((2, true), true)]],
      [[((0, true), true), ((1, true), true), ((2, true), true)],
       [((0, true), true), ((1, true), true), ((2, false), true)],
       [((0, true), true), ((1, false), true), ((2, true), true)],
       [((0, true), true), ((1, false), true), ((2, false), true)],
       [((2, true), false), ((1, true), false), ((0, true), false)],
       [((2, true), false), ((1, true), false), ((0, false), false)],
       [((2, true), false), ((1, false), false), ((0, true), false)],
       [((2, true), false), ((1, false), false), ((0, false), false)],
       [((0, false), true), ((1, true), true), ((2, true), true)],
       [((0, false), true), ((1, true), true), ((2, false), true)],
       [((0, false), true), ((1, false), true), ((2, true), true)],
       [((0, false), true), ((1, false), true), ((2, false), true)],
       [((2, false), false), ((1, true), false), ((0, true), false)],
       [((2, false), false), ((1, true), false), ((0, false), false)],
       [((2, false), false), ((1, false), false), ((0, true), false)],
       [((2, false), false), ((1, false), false), ((0, false), false)]],
      [[((0, true), true), ((1, true), true), ((1, false), false), ((0, true), false)],
       [((0, true), true), ((1, true), true), ((1, false), false), ((0, false), false)],
       [((0, true), true), ((0, false), false), ((0, true), true), ((0, false), false)],
       [((0, true), true), ((0, false), false), ((2, true), false), ((2, false), true)],
       [((0, true), true), ((0, false), false), ((2, false), false), ((2, true), true)],
       [((0, true), true), ((1, false), true), ((1, true), false), ((0, true), false)],
       [((0, true), true), ((1, false), true), ((1, true), false), ((0, false), false)],
       [((2, true), false), ((1, true), false), ((1, false), true), ((2, true), true)],
       [((2, true), false), ((1, true), false), ((1, false), true), ((2, false), true)],
       [((2, true), false), ((1, false), false), ((1, true), true), ((2, true), true)],
       [((2, true), false), ((1, false), false), ((1, true), true), ((2, false), true)],
       [((2, true), false), ((2, false), true), ((0, true), true), ((0, false), false)],
       [((2, true), false), ((2, false), true), ((2, true), false), ((2, false), true)],
       [((2, true), false), ((2, false), true), ((0, false), true), ((0, true), false)],
       [((0, false), true), ((0, true), false), ((2, true), false), ((2, false), true)],
       [((0, false), true), ((0, true), false), ((0, false), true), ((0, true), false)],
       [((0, false), true), ((0, true), false), ((2, false), false), ((2, true), true)],
       [((0, false), true), ((1, true), true), ((1, false), false), ((0, true), false)],
       [((0, false), true), ((1, true), true), ((1, false), false), ((0, false), false)],
       [((0, false), true), ((1, false), true), ((1, true), false), ((0, true), false)],
       [((0, false), true), ((1, false), true), ((1, true), false), ((0, false), false)],
       [((2, false), false), ((1, true), false), ((1, false), true), ((2, true), true)],
       [((2, false), false), ((1, true), false), ((1, false), true), ((2, false), true)],
       [((2, false), false), ((2, true), true), ((0, true), true), ((0, false), false)],
       [((2, false), false), ((2, true), true), ((0, false), true), ((0, true), false)],
       [((2, false), false), ((2, true), true), ((2, false), false), ((2, true), true)],
       [((2, false), false), ((1, false), false), ((1, true), true), ((2, true), true)],
       [((2, false), false), ((1, false), false), ((1, true), true), ((2, false), true)]]],
    [
      [[((0, true), true)],
       [((0, false), true)]],
      [[((2, true), false), ((1, true), false)],
       [((2, true), false), ((1, false), false)],
       [((2, false), false), ((1, true), false)],
       [((2, false), false), ((1, false), false)]],
      [[((0, true), true), ((1, true), true), ((1, false), false)],
       [((0, true), true), ((0, false), false), ((0, true), true)],
       [((0, true), true), ((1, false), true), ((1, true), false)],
       [((2, true), false), ((2, false), true), ((0, true), true)],
       [((2, true), false), ((2, false), true), ((0, false), true)],
       [((0, false), true), ((0, true), false), ((0, false), true)],
       [((0, false), true), ((1, true), true), ((1, false), false)],
       [((0, false), true), ((1, false), true), ((1, true), false)],
       [((2, false), false), ((2, true), true), ((0, true), true)],
       [((2, false), false), ((2, true), true), ((0, false), true)]],
      [[((0, true), true), ((1, true), true), ((2, true), true), ((0, true), true)],
       [((0, true), true), ((1, true), true), ((2, true), true), ((0, false), true)],
       [((0, true), true), ((1, true), true), ((2, false), true), ((0, true), true)],
       [((0, true), true), ((1, true), true), ((2, false), true), ((0, false), true)],
       [((0, true), true), ((0, false), false), ((2, true), false), ((1, true), false)],
       [((0, true), true), ((0, false), false), ((2, true), false), ((1, false), false)],
       [((0, true), true), ((0, false), false), ((2, false), false), ((1, true), false)],
       [((0, true), true), ((0, false), false), ((2, false), false), ((1, false), false)],
       [((0, true), true), ((1, false), true), ((2, true), true), ((0, true), true)],
       [((0, true), true), ((1, false), true), ((2, true), true), ((0, false), true)],
       [((0, true), true), ((1, false), true), ((2, false), true), ((0, true), true)],
       [((0, true), true), ((1, false), true), ((2, false), true), ((0, false), true)],
       [((2, true), false), ((1, true), false), ((0, true), false), ((0, false), true)],
       [((2, true), false), ((1, true), false), ((0, false), false), ((0, true), true)],
       [((2, true), false), ((1, true), false), ((1, false), true), ((1, true), false)],
       [((2, true), false), ((1, false), false), ((0, true), false), ((0, false), true)],
       [((2, true), false), ((1, false), false), ((1, true), true), ((1, false), false)],
       [((2, true), false), ((1, false), false), ((0, false), false), ((0, true), true)],
       [((2, true), false), ((2, false), true), ((2, true), false), ((1, true), false)],
       [((2, true), false), ((2, false), true), ((2, true), false), ((1, false), false)],
       [((0, false), true), ((0, true), false), ((2, true), false), ((1, true), false)],
       [((0, false), true), ((0, true), false), ((2, true), false), ((1, false), false)],
       [((0, false), true), ((0, true), false), ((2, false), false), ((1, true), false)],
       [((0, false), true), ((0, true), false), ((2, false), false), ((1, false), false)],
       [((0, false), true), ((1, true), true), ((2, true), true), ((0, true), true)],
       [((0, false), true), ((1, true), true), ((2, true), true), ((0, false), true)],
       [((0, false), true), ((1, true), true), ((2, false), true), ((0, true), true)],
       [((0, false), true), ((1, true), true), ((2, false), true), ((0, false), true)],
       [((0, false), true), ((1, false), true), ((2, true), true), ((0, true), true)],
       [((0, false), true), ((1, false), true), ((2, true), true), ((0, false), true)],
       [((0, false), true), ((1, false), true), ((2, false), true), ((0, true), true)],
       [((0, false), true), ((1, false), true), ((2, false), true), ((0, false), true)],
       [((2, false), false), ((1, true), false), ((0, true), false), ((0, false), true)],
       [((2, false), false), ((1, true), false), ((0, false), false), ((0, true), true)],
       [((2, false), false), ((1, true), false), ((1, false), true), ((1, true), false)],
       [((2, false), false), ((2, true), true), ((2, false), false), ((1, true), false)],
       [((2, false), false), ((2, true), true), ((2, false), false), ((1, false), false)],
       [((2, false), false), ((1, false), false), ((0, true), false), ((0, false), true)],
       [((2, false), false), ((1, false), false), ((1, true), true), ((1, false), false)],
       [((2, false), false), ((1, false), false), ((0, false), false), ((0, true), true)]]],
    [
      [[((2, true), false)],
       [((2, false), false)]],
      [[((0, true), true), ((1, true), true)],
       [((0, true), true), ((1, false), true)],
       [((0, false), true), ((1, true), true)],
       [((0, false), true), ((1, false), true)]],
      [[((0, true), true), ((0, false), false), ((2, true), false)],
       [((0, true), true), ((0, false), false), ((2, false), false)],
       [((2, true), false), ((1, true), false), ((1, false), true)],
       [((2, true), false), ((1, false), false), ((1, true), true)],
       [((2, true), false), ((2, false), true), ((2, true), false)],
       [((0, false), true), ((0, true), false), ((2, true), false)],
       [((0, false), true), ((0, true), false), ((2, false), false)],
       [((2, false), false), ((1, true), false), ((1, false), true)],
       [((2, false), false), ((2, true), true), ((2, false), false)],
       [((2, false), false), ((1, false), false), ((1, true), true)]],
      [[((0, true), true), ((1, true), true), ((2, true), true), ((2, false), false)],
       [((0, true), true), ((1, true), true), ((1, false), false), ((1, true), true)],
       [((0, true), true), ((1, true), true), ((2, false), true), ((2, true), false)],
       [((0, true), true), ((0, false), false), ((0, true), true), ((1, true), true)],
       [((0, true), true), ((0, false), false), ((0, true), true), ((1, false), true)],
       [((0, true), true), ((1, false), true), ((1, true), false), ((1, false), true)],
       [((0, true), true), ((1, false), true), ((2, true), true), ((2, false), false)],
       [((0, true), true), ((1, false), true), ((2, false), true), ((2, true), false)],
       [((2, true), false), ((1, true), false), ((0, true), false), ((2, true), false)],
       [((2, true), false), ((1, true), false), ((0, true), false), ((2, false), false)],
       [((2, true), false), ((1, true), false), ((0, false), false), ((2, true), false)],
       [((2, true), false), ((1, true), false), ((0, false), false), ((2, false), false)],
       [((2, true), false), ((1, false), false), ((0, true), false), ((2, true), false)],
       [((2, true), false), ((1, false), false), ((0, true), false), ((2, false), false)],
       [((2, true), false), ((1, false), false), ((0, false), false), ((2, true), false)],
       [((2, true), false), ((1, false), false), ((0, false), false), ((2, false), false)],
       [((2, true), false), ((2, false), true), ((0, true), true), ((1, true), true)],
       [((2, true), false), ((2, false), true), ((0, true), true), ((1, false), true)],
       [((2, true), false), ((2, false), true), ((0, false), true), ((1, true), true)],
       [((2, true), false), ((2, false), true), ((0, false), true), ((1, false), true)],
       [((0, false), true), ((0, true), false), ((0, false), true), ((1, true), true)],
       [((0, false), true), ((0, true), false), ((0, false), true), ((1, false), true)],
       [((0, false), true), ((1, true), true), ((2, true), true), ((2, false), false)],
       [((0, false), true), ((1, true), true), ((1, false), false), ((1, true), true)],
       [((0, false), true), ((1, true), true), ((2, false), true), ((2, true), false)],
       [((0, false), true), ((1, false), true), ((1, true), false), ((1, false), true)],
       [((0, false), true), ((1, false), true), ((2, true), true), ((2, false), false)],
       [((0, false), true), ((1, false), true), ((2, false), true), ((2, true), false)],
       [((2, false), false), ((1, true), false), ((0, true), false), ((2, true), false)],
       [((2, false), false), ((1, true), false), ((0, true), false), ((2, false), false)],
       [((2, false), false), ((1, true), false), ((0, false), false), ((2, true), false)],
       [((2, false), false), ((1, true), false), ((0, false), false), ((2, false), false)],
       [((2, false), false), ((2, true), true), ((0, true), true), ((1, true), true)],
       [((2, false), false), ((2, true), true), ((0, true), true), ((1, false), true)],
       [((2, false), false), ((2, true), true), ((0, false), true), ((1, true), true)],
       [((2, false), false), ((2, true), true), ((0, false), true), ((1, false), true)],
       [((2, false), false), ((1, false), false), ((0, true), false), ((2, true), false)],
       [((2, false), false), ((1, false), false), ((0, true), false), ((2, false), false)],
       [((2, false), false), ((1, false), false), ((0, false), false), ((2, true), false)],
       [((2, false), false), ((1, false), false), ((0, false), false), ((2, false), false)]]]],
  [
    [
      [[((0, true), false)],
       [((0, false), false)]],
      [[((1, true), true), ((2, true), true)],
       [((1, true), true), ((2, false), true)],
       [((1, false), true), ((2, true), true)],
       [((1, false), true), ((2, false), true)]],
      [[((0, true), false), ((2, true), false), ((2, false), true)],
       [((0, true), false), ((0, false), true), ((0, true), false)],
       [((0, true), false), ((2, false), false), ((2, true), true)],
       [((1, true), true), ((1, false), false), ((0, true), false)],
       [((1, true), true), ((1, false), false), ((0, false), false)],
       [((0, false), false), ((0, true), true), ((0, false), false)],
       [((0, false), false), ((2, true), false), ((2, false), true)],
       [((0, false), false), ((2, false), false), ((2, true), true)],
       [((1, false), true), ((1, true), false), ((0, true), false)],
       [((1, false), true), ((1, true), false), ((0, false), false)]],
      [[((0, true), false), ((2, true), false), ((1, true), false), ((0, true), false)],
       [((0, true), false), ((2, true), false), ((1, true), false), ((0, false), false)],
       [((0, true), false), ((2, true), false), ((1, false), false), ((0, true), false)],
       [((0, true), false), ((2, true), false), ((1, false), false), ((0, false), false)],
       [((0, true), false), ((0, false), true), ((1, true), true), ((2, true), true)],
       [((0, true), false), ((0, false), true), ((1, true), true), ((2, false), true)],
       [((0, true), false), ((0, false), true), ((1, false), true), ((2, true), true)],
       [((0, true), false), ((0, false), true), ((1, false), true), ((2, false), true)],
       [((0, true), false), ((2, false), false), ((1, true), false), ((0, true), false)],
       [((0, true), false), ((2, false), false), ((1, true), false), ((0, false), false)],
       [((0, true), false), ((2, false), false), ((1, false), false), ((0, true), false)],
       [((0, true), false), ((2, false), false), ((1, false), false), ((0, false), false)],
       [((1, true), true), ((2, true), true), ((0, true), true), ((0, false), false)],
       [((1, true), true), ((2, true), true), ((0, false), true), ((0, true), false)],
       [((1, true), true), ((2, true), true), ((2, false), false), ((2, true), true)],
       [((1, true), true), ((1, false), false), ((1, true), true), ((2, true), true)],
       [((1, true), true), ((1, false), false), ((1, true), true), ((2, false), true)],
       [((1, true), true), ((2, false), true), ((0, true), true), ((0, false), false)],
       [((1, true), true), ((2, false), true), ((2, true), false), ((2, false), true)],
       [((1, true), true), ((2, false), true), ((0, false), true), ((0, true), false)],
       [((0, false), false), ((0, true), true), ((1, true), true), ((2, true), true)],
       [((0, false), false), ((0, true), true), ((1, true), true), ((2, false), true)],
       [((0, false), false), ((0, true), true), ((1, false), true), ((2, true), true)],
       [((0, false), false), ((0, true), true), ((1, false), true), ((2, false), true)],
       [((0, false), false), ((2, true), false), ((1, true), false), ((0, true), false)],
       [((0, false), false), ((2, true), false), ((1, true), false), ((0, false), false)],
       [((0, false), false), ((2, true), false), ((1, false), false), ((0, true), false)],
       [((0, false), false), ((2, true), false), ((1, false), false), ((0, false), false)],
       [((0, false), false), ((2, false), false), ((1, true), false), ((0, true), false)],
       [((0, false), false), ((2, false), false), ((1, true), false), ((0, false), false)],
       [((0, false), false), ((2, false), false), ((1, false), false), ((0, true), false)],
       [((0, false), false), ((2, false), false), ((1, false), false), ((0, false), false)],
       [((1, false), true), ((1, true), false), ((1, false), true), ((2, true), true)],
       [((1, false), true), ((1, true), false), ((1, false), true), ((2, false), true)],
       [((1, false), true), ((2, true), true), ((0, true), true), ((0, false), false)],
       [((1, false), true), ((2, true), true), ((0, false), true), ((0, true), false)],
       [((1, false), true), ((2, true), true), ((2, false), false), ((2, true), true)],
       [((1, false), true), ((2, false), true), ((0, true), true), ((0, false), false)],
       [((1, false), true), ((2, false), true), ((2, true), false), ((2, false), true)],
       [((1, false), true), ((2, false), true), ((0, false), true), ((0, true), false)]]],
    [
      [],
      [[((0, true), false), ((0, false), true)],
       [((1, true), true), ((1, false), false)],
       [((0, false), false), ((0, true), true)],
       [((1, false), true), ((1, true), false)]],
      [[((0, true), false), ((2, true), false), ((1, true), false)],
       [((0, true), false), ((2, true), false), ((1, false), false)],
       [((0, true), false), ((2, false), false), ((1, true), false)],
       [((0, true), false), ((2, false), false), ((1, false), false)],
       [((1, true), true), ((2, true), true), ((0, true), true)],
       [((1, true), true), ((2, true), true), ((0, false), true)],
       [((1, true), true), ((2, false), true), ((0, true), true)],
       [((1, true), true), ((2, false), true), ((0, false), true)],
       [((0, false), false), ((2, true), false), ((1, true), false)],
       [((0, false), false), ((2, true), false), ((1, false), false)],
       [((0, false), false), ((2, false), false), ((1, true), false)],
       [((0, false), false), ((2, false), false), ((1, false), false)],
       [((1, false), true), ((2, true), true), ((0, true), true)],
       [((1, false), true), ((2, true), true), ((0, false), true)],
       [((1, false), true), ((2, false), true), ((0, true), true)],
       [((1, false), true), ((2, false), true), ((0, false), true)]],
      [[((0, true), false), ((2, true), false), ((2, false), true), ((0, true), true)],
       [((0, true), false), ((2, true), false), ((2, false), true), ((0, false), true)],
       [((0, true), false), ((0, false), true), ((0, true), false), ((0, false), true)],
       [((0, true), false), ((0, false), true), ((1, true), true), ((1, false), false)],
       [((0, true), false), ((0, false), true), ((1, false), true), ((1, true), false)],
       [((0, true), false), ((2, false), false), ((2, true), true), ((0, true), true)],
       [((0, true), false), ((2, false), false), ((2, true), true), ((0, false), true)],
       [((1, true), true), ((2, true), true), ((2, false), false), ((1, true), false)],
       [((1, true), true), ((2, true), true), ((2, false), false), ((1, false), false)],
       [((1, true), true), ((1, false), false), ((0, true), false), ((0, false), true)],
       [((1, true), true), ((1, false), false), ((1, true), true), ((1, false), false)],
       [((1, true), true), ((1, false), false), ((0, false), false), ((0, true), true)],
       [((1, true), true), ((2, false), true), ((2, true), false), ((1, true), false)],
       [((1, true), true), ((2, false), true), ((2, true), false), ((1, false), false)],
       [((0, false), false), ((0, true), true), ((1, true), true), ((1, false), false)],
       [((0, false), false), ((0, true), true), ((0, false), false), ((0, true), true)],
       [((0, false), false), ((0, true), true), ((1, false), true), ((1, true), false)],
       [((0, false), false), ((2, true), false), ((2, false), true), ((0, true), true)],
       [((0, false), false), ((2, true), false), ((2, false), true), ((0, false), true)],
       [((0, false), false), ((2, false), false), ((2, true), true), ((0, true), true)],
       [((0, false), false), ((2, false), false), ((2, true), true), ((0, false), true)],
       [((1, false), true), ((1, true), false), ((0, true), false), ((0, false), true)],
       [((1, false), true), ((1, true), false), ((0, false), false), ((0, true), true)],
       [((1, false), true), ((1, true), false), ((1, false), true), ((1, true), false)],
       [((1, false), true), ((2, true), true), ((2, false), false), ((1, true), false)],
       [((1, false), true), ((2, true), true), ((2, false), false), ((1, false), false)],
       [((1, false), true), ((2, false), true), ((2, true), false), ((1, true), false)],
       [((1, false), true), ((2, false), true), ((2, true), false), ((1, false), false)]]],
    [
      [[((1, true), true)],
       [((1, false), true)]],
      [[((0, true), false), ((2, true), false)],
       [((0, true), false), ((2, false), false)],
       [((0, false), false), ((2, true), false)],
       [((0, false), false), ((2, false), false)]],
      [[((0, true), false), ((0, false), true), ((1, true), true)],
       [((0, true), false), ((0, false), true), ((1, false), true)],
       [((1, true), true), ((2, true), true), ((2, false), false)],
       [((1, true), true), ((1, false), false), ((1, true), true)],
       [((1, true), true), ((2, false), true), ((2, true), false)],
       [((0, false), false), ((0, true), true), ((1, true), true)],
       [((0, false), false), ((0, true), true), ((1, false), true)],
       [((1, false), true), ((1, true), false), ((1, false), true)],
       [((1, false), true), ((2, true), true), ((2, false), false)],
       [((1, false), true), ((2, false), true), ((2, true), false)]],
      [[((0, true), false), ((2, true), false), ((1, true), false), ((1, false), true)],
       [((0, true), false), ((2, true), false), ((1, false), false), ((1, true), true)],
       [((0, true), false), ((2, true), false), ((2, false), true), ((2, true), false)],
       [((0, true), false), ((0, false), true), ((0, true), false), ((2, true), false)],
       [((0, true), false), ((0, false), true), ((0, true), false), ((2, false), false)],
       [((0, true), false), ((2, false), false), ((1, true), false), ((1, false), true)],
       [((0, true), false), ((2, false), false), ((2, true), true), ((2, false), false)],
       [((0, true), false), ((2, false), false), ((1, false), false), ((1, true), true)],
       [((1, true), true), ((2, true), true), ((0, true), true), ((1, true), true)],
       [((1, true), true), ((2, true), true), ((0, true), true), ((1, false), true)],
       [((1, true), true), ((2, true), true), ((0, false), true), ((1, true), true)],
       [((1, true), true), ((2, true), true), ((0, false), true), ((1, false), true)],
       [((1, true), true), ((1, false), false), ((0, true), false), ((2, true), false)],
       [((1, true), true), ((1, false), false), ((0, true), false), ((2, false), false)],
       [((1, true), true), ((1, false), false), ((0, false), false), ((2, true), false)],
       [((1, true), true), ((1, false), false), ((0, false), false), ((2, false), false)],
       [((1, true), true), ((2, false), true), ((0, true), true), ((1, true), true)],
       [((1, true), true), ((2, false), true), ((0, true), true), ((1, false), true)],
       [((1, true), true), ((2, false), true), ((0, false), true), ((1, true), true)],
       [((1, true), true), ((2, false), true), ((0, false), true), ((1, false), true)],
       [((0, false), false), ((0, true), true), ((0, false), false), ((2, true), false)],
       [((0, false), false), ((0, true), true), ((0, false), false), ((2, false), false)],
       [((0, false), false), ((2, true), false), ((1, true), false), ((1, false), true)],
       [((0, false), false), ((2, true), false), ((1, false), false), ((1, true), true)],
       [((0, false), false), ((2, true), false), ((2, false), true), ((2, true), false)],
       [((0, false), false), ((2, false), false), ((1, true), false), ((1, false), true)],
       [((0, false), false), ((2, false), false), ((2, true), true), ((2, false), false)],
       [((0, false), false), ((2, false), false), ((1, false), false), ((1, true), true)],
       [((1, false), true), ((1, true), false), ((0, true), false), ((2, true), false)],
       [((1, false), true), ((1, true), false), ((0, true), false), ((2, false), false)],
       [((1, false), true), ((1, true), false), ((0, false), false), ((2, true), false)],
       [((1, false), true), ((1, true), false), ((0, false), false), ((2, false), false)],
       [((1, false), true), ((2, true), true), ((0, true), true), ((1, true), true)],
       [((1, false), true), ((2, true), true), ((0, true), true), ((1, false), true)],
       [((1, false), true), ((2, true), true), ((0, false), true), ((1, true), true)],
       [((1, false), true), ((2, true), true), ((0, false), true), ((1, false), true)],
       [((1, false), true), ((2, false), true), ((0, true), true), ((1, true), true)],
       [((1, false), true), ((2, false), true), ((0, true), true), ((1, false), true)],
       [((1, false), true), ((2, false), true), ((0, false), true), ((1, true), true)],
       [((1, false), true), ((2, false), true), ((0, false), true), ((1, false), true)]]]],
  [
    [
      [[((2, true), true)],
       [((2, false), true)]],
      [[((1, true), false), ((0, true), false)],
       [((1, true), false), ((0, false), false)],
       [((1, false), false), ((0, true), false)],
       [((1, false), false), ((0, false), false)]],
      [[((1, true), false), ((1, false), true), ((2, true), true)],
       [((1, true), false), ((1, false), true), ((2, false), true)],
       [((2, true), true), ((0, true), true), ((0, false), false)],
       [((2, true), true), ((0, false), true), ((0, true), false)],
       [((2, true), true), ((2, false), false), ((2, true), true)],
       [((1, false), false), ((1, true), true), ((2, true), true)],
       [((1, false), false), ((1, true), true), ((2, false), true)],
       [((2, false), true), ((0, true), true), ((0, false), false)],
       [((2, false), true), ((2, true), false), ((2, false), true)],
       [((2, false), true), ((0, false), true), ((0, true), false)]],
      [[((1, true), false), ((0, true), false), ((2, true), false), ((2, false), true)],
       [((1, true), false), ((0, true), false), ((0, false), true), ((0, true), false)],
       [((1, true), false), ((0, true), false), ((2, false), false), ((2, true), true)],
       [((1, true), false), ((0, false), false), ((0, true), true), ((0, false), false)],
       [((1, true), false), ((0, false), false), ((2, true), false), ((2, false), true)],
       [((1, true), false), ((0, false), false), ((2, false), false), ((2, true), true)],
       [((1, true), false), ((1, false), true), ((1, true), false), ((0, true), false)],
       [((1, true), false), ((1, false), true), ((1, true), false), ((0, false), false)],
       [((2, true), true), ((0, true), true), ((1, true), true), ((2, true), true)],
       [((2, true), true), ((0, true), true), ((1, true), true), ((2, false), true)],
       [((2, true), true), ((0, true), true), ((1, false), true), ((2, true), true)],
       [((2, true), true), ((0, true), true), ((1, false), true), ((2, false), true)],
       [((2, true), true), ((0, false), true), ((1, true), true), ((2, true), true)],
       [((2, true), true), ((0, false), true), ((1, true), true), ((2, false), true)],
       [((2, true), true), ((0, false), true), ((1, false), true), ((2, true), true)],
       [((2, true), true), ((0, false), true), ((1, false), true), ((2, false), true)],
       [((2, true), true), ((2, false), false), ((1, true), false), ((0, true), false)],
       [((2, true), true), ((2, false), false), ((1, true), false), ((0, false), false)],
       [((2, true), true), ((2, false), false), ((1, false), false), ((0, true), false)],
       [((2, true), true), ((2, false), false), ((1, false), false), ((0, false), false)],
       [((1, false), false), ((0, true), false), ((2, true), false), ((2, false), true)],
       [((1, false), false), ((0, true), false), ((0, false), true), ((0, true), false)],
       [((1, false), false), ((0, true), false), ((2, false), false), ((2, true), true)],
       [((1, false), false), ((1, true), true), ((1, false), false), ((0, true), false)],
       [((1, false), false), ((1, true), true), ((1, false), false), ((0, false), false)],
       [((1, false), false), ((0, false), false), ((0, true), true), ((0, false), false)],
       [((1, false), false), ((0, false), false), ((2, true), false), ((2, false), true)],
       [((1, false), false), ((0, false), false), ((2, false), false), ((2, true), true)],
       [((2, false), true), ((0, true), true), ((1, true), true), ((2, true), true)],
       [((2, false), true), ((0, true), true), ((1, true), true), ((2, false), true)],
       [((2, false), true), ((0, true), true), ((1, false), true), ((2, true), true)],
       [((2, false), true), ((0, true), true), ((1, false), true), ((2, false), true)],
       [((2, false), true), ((2, true), false), ((1, true), false), ((0, true), false)],
       [((2, false), true), ((2, true), false), ((1, true), false), ((0, false), false)],
       [((2, false), true), ((2, true), false), ((1, false), false), ((0, true), false)],
       [((2, false), true), ((2, true), false), ((1, false), false), ((0, false), false)],
       [((2, false), true), ((0, false), true), ((1, true), true), ((2, true), true)],
       [((2, false), true), ((0, false), true), ((1, true), true), ((2, false), true)],
       [((2, false), true), ((0, false), true), ((1, false), true), ((2, true), true)],
       [((2, false), true), ((0, false), true), ((1, false), true), ((2, false), true)]]],
    [
      [[((1, true), false)],
       [((1, false), false)]],
      [[((2, true), true), ((0, true), true)],
       [((2, true), true), ((0, false), true)],
       [((2, false), true), ((0, true), true)],
       [((2, false), true), ((0, false), true)]],
      [[((1, true), false), ((0, true), false), ((0, false), true)],
       [((1, true), false), ((0, false), false), ((0, true), true)],
       [((1, true), false), ((1, false), true), ((1, true), false)],
       [((2, true), true), ((2, false), false), ((1, true), false)],
       [((2, true), true), ((2, false), false), ((1, false), false)],
       [((1, false), false), ((0, true), false), ((0, false), true)],
       [((1, false), false), ((1, true), true), ((1, false), false)],
       [((1, false), false), ((0, false), false), ((0, true), true)],
       [((2, false), true), ((2, true), false), ((1, true), false)],
       [((2, false), true), ((2, true), false), ((1, false), false)]],
      [[((1, true), false), ((0, true), false), ((2, true), false), ((1, true), false)],
       [((1, true), false), ((0, true), false), ((2, true), false), ((1, false), false)],
       [((1, true), false), ((0, true), false), ((2, false), false), ((1, true), false)],
       [((1, true), false), ((0, true), false), ((2, false), false), ((1, false), false)],
       [((1, true), false), ((0, false), false), ((2, true), false), ((1, true), false)],
       [((1, true), false), ((0, false), false), ((2, true), false), ((1, false), false)],
       [((1, true), false), ((0, false), false), ((2, false), false), ((1, true), false)],
       [((1, true), false), ((0, false), false), ((2, false), false), ((1, false), false)],
       [((1, true), false), ((1, false), true), ((2, true), true), ((0, true), true)],
       [((1, true), false), ((1, false), true), ((2, true), true), ((0, false), true)],
       [((1, true), false), ((1, false), true), ((2, false), true), ((0, true), true)],
       [((1, true), false), ((1, false), true), ((2, false), true), ((0, false), true)],
       [((2, true), true), ((0, true), true), ((1, true), true), ((1, false), false)],
       [((2, true), true), ((0, true), true), ((0, false), false), ((0, true), true)],
       [((2, true), true), ((0, true), true), ((1, false), true), ((1, true), false)],
       [((2, true), true), ((0, false), true), ((0, true), false), ((0, false), true)],
       [((2, true), true), ((0, false), true), ((1, true), true), ((1, false), false)],
       [((2, true), true), ((0, false), true), ((1, false), true), ((1, true), false)],
       [((2, true), true), ((2, false), false), ((2, true), true), ((0, true), true)],
       [((2, true), true), ((2, false), false), ((2, true), true), ((0, false), true)],
       [((1, false), false), ((0, true), false), ((2, true), false), ((1, true), false)],
       [((1, false), false), ((0, true), false), ((2, true), false), ((1, false), false)],
       [((1, false), false), ((0, true), false), ((2, false), false), ((1, true), false)],
       [((1, false), false), ((0, true), false), ((2, false), false), ((1, false), false)],
       [((1, false), false), ((1, true), true), ((2, true), true), ((0, true), true)],
       [((1, false), false), ((1, true), true), ((2, true), true), ((0, false), true)],
       [((1, false), false), ((1, true), true), ((2, false), true), ((0, true), true)],
       [((1, false), false), ((1, true), true), ((2, false), true), ((0, false), true)],
       [((1, false), false), ((0, false), false), ((2, true), false), ((1, true), false)],
       [((1, false), false), ((0, false), false), ((2, true), false), ((1, false), false)],
       [((1, false), false), ((0, false), false), ((2, false), false), ((1, true), false)],
       [((1, false), false), ((0, false), false), ((2, false), false), ((1, false), false)],
       [((2, false), true), ((0, true), true), ((1, true), true), ((1, false), false)],
       [((2, false), true), ((0, true), true), ((0, false), false), ((0, true), true)],
       [((2, false), true), ((0, true), true), ((1, false), true), ((1, true), false)],
       [((2, false), true), ((2, true), false), ((2, false), true), ((0, true), true)],
       [((2, false), true), ((2, true), false), ((2, false), true), ((0, false), true)],
       [((2, false), true), ((0, false), true), ((0, true), false), ((0, false), true)],
       [((2, false), true), ((0, false), true), ((1, true), true), ((1, false), false)],
       [((2, false), true), ((0, false), true), ((1, false), true), ((1, true), false)]]],
    [
      [],
      [[((1, true), false), ((1, false), true)],
       [((2, true), true), ((2, false), false)],
       [((1, false), false), ((1, true), true)],
       [((2, false), true), ((2, true), false)]],
      [[((1, true), false), ((0, true), false), ((2, true), false)],
       [((1, true), false), ((0, true), false), ((2, false), false)],
       [((1, true), false), ((0, false), false), ((2, true), false)],
       [((1, true), false), ((0, false), false), ((2, false), false)],
       [((2, true), true), ((0, true), true), ((1, true), true)],
       [((2, true), true), ((0, true), true), ((1, false), true)],
       [((2, true), true), ((0, false), true), ((1, true), true)],
       [((2, true), true), ((0, false), true), ((1, false), true)],
       [((1, false), false), ((0, true), false), ((2, true), false)],
       [((1, false), false), ((0, true), false), ((2, false), false)],
       [((1, false), false), ((0, false), false), ((2, true), false)],
       [((1, false), false), ((0, false), false), ((2, false), false)],
       [((2, false), true), ((0, true), true), ((1, true), true)],
       [((2, false), true), ((0, true), true), ((1, false), true)],
       [((2, false), true), ((0, false), true), ((1, true), true)],
       [((2, false), true), ((0, false), true), ((1, false), true)]],
      [[((1, true), false), ((0, true), false), ((0, false), true), ((1, true), true)],
       [((1, true), false), ((0, true), false), ((0, false), true), ((1, false), true)],
       [((1, true), false), ((0, false), false), ((0, true), true), ((1, true), true)],
       [((1, true), false), ((0, false), false), ((0, true), true), ((1, false), true)],
       [((1, true), false), ((1, false), true), ((1, true), false), ((1, false), true)],
       [((1, true), false), ((1, false), true), ((2, true), true), ((2, false), false)],
       [((1, true), false), ((1, false), true), ((2, false), true), ((2, true), false)],
       [((2, true), true), ((0, true), true), ((0, false), false), ((2, true), false)],
       [((2, true), true), ((0, true), true), ((0, false), false), ((2, false), false)],
       [((2, true), true), ((0, false), true), ((0, true), false), ((2, true), false)],
       [((2, true), true), ((0, false), true), ((0, true), false), ((2, false), false)],
       [((2, true), true), ((2, false), false), ((1, true), false), ((1, false), true)],
       [((2, true), true), ((2, false), false), ((2, true), true), ((2, false), false)],
       [((2, true), true), ((2, false), false), ((1, false), false), ((1, true), true)],
       [((1, false), false), ((0, true), false), ((0, false), true), ((1, true), true)],
       [((1, false), false), ((0, true), false), ((0, false), true), ((1, false), true)],
       [((1, false), false), ((1, true), true), ((2, true), true), ((2, false), false)],
       [((1, false), false), ((1, true), true), ((1, false), false), ((1, true), true)],
       [((1, false), false), ((1, true), true), ((2, false), true), ((2, true), false)],
       [((1, false), false), ((0, false), false), ((0, true), true), ((1, true), true)],
       [((1, false), false), ((0, false), false), ((0, true), true), ((1, false), true)],
       [((2, false), true), ((0, true), true), ((0, false), false), ((2, true), false)],
       [((2, false), true), ((0, true), true), ((0, false), false), ((2, false), false)],
       [((2, false), true), ((2, true), false), ((1, true), false), ((1, false), true)],
       [((2, false), true), ((2, true), false), ((1, false), false), ((1, true), true)],
       [((2, false), true), ((2, true), false), ((2, false), true), ((2, true), false)],
       [((2, false), true), ((0, false), true), ((0, true), false), ((2, true), false)],
       [((2, false), true), ((0, false), true), ((0, true), false), ((2, false), false)]]]]]

/-- Reduced edge paths from `u` to `w` of length `n`, read off `pathTable`. -/
def ptab3 (u w : ZMod 3) (n : ℕ) : List (List L3) :=
  ((pathTable.getD u.val []).getD w.val []).getD (n - 1) []

theorem ptab3_complete : ∀ u w : ZMod 3, ∀ n : Fin 4, ∀ l ∈ walks3 u (n.val + 1),
    (decide ((braceletGraph 3).IsPath u w l) && chainB redRel3 l) = true →
      l ∈ ptab3 u w (n.val + 1) := by
  decide +kernel

/-- All reduced edge paths from `u` to `w` of length between `1` and `m` (for `m ≤ 4`). -/
def cands3 (u w : ZMod 3) (m : ℕ) : List (List L3) :=
  (List.range m).flatMap fun n => ptab3 u w (n + 1)

lemma mem_cands3 {u w : ZMod 3} {l : List L3} {m : ℕ} (hp : (braceletGraph 3).IsPath u w l)
    (hr : FreeGroup.IsReduced l) (h0 : l ≠ []) (hm : l.length ≤ m) (h4 : m ≤ 4) :
    l ∈ cands3 u w m := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h0
  simp only [List.length_cons] at hm
  simp only [cands3, List.mem_flatMap, List.mem_range]
  refine ⟨l'.length, by omega, ?_⟩
  have h := ptab3_complete u w ⟨l'.length, by omega⟩ (a :: l') (mem_walks3 (a :: l') u w hp)
  simp only [hp, decide_true, chainB_of_isReduced3 _ hr, Bool.and_self, forall_const] at h
  exact h

/-! ### Transition data of an edge assignment `E` -/

/-- The transition matrix of the edge assignment `E`. -/
def matD (E : E3 → List L3) (i j : E3) : ℕ := (E i).countP fun a => a.1 = j

/-- The entry sum of `matD E` (the total length of the edge images). -/
def lenSum (E : E3 → List L3) : ℕ := (allE.map fun e => (E e).length).sum

/-- `(matD E *ᵥ v) i`, computed directly from the path `E i`. -/
def mulD (E : E3 → List L3) (v : E3 → ℕ) (i : E3) : ℕ := (E i).foldr (fun a s => v a.1 + s) 0

lemma mulD_eq (E : E3 → List L3) (v : E3 → ℕ) (i : E3) :
    mulD E v i = ∑ j, matD E i j * v j := by
  unfold mulD matD
  induction E i with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, add_comm]
    simp only [List.countP_cons, add_mul, Finset.sum_add_distrib, decide_eq_true_eq, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma entrySum_eq_lenSum (g : GraphMap (braceletGraph 3)) :
    matrixEntrySum g.transitionMatrix = lenSum g.emap := by
  have h : matrixEntrySum g.transitionMatrix = ∑ i, outDeg g.transitionMatrix i := rfl
  rw [h, lenSum, sum_allE]
  exact Finset.sum_congr rfl fun i _ => GraphMap.outDeg_transitionMatrix g i

lemma mulVec_apply3 (g : GraphMap (braceletGraph 3)) (x : E3 → ℝ) (i : E3) :
    ((g.transitionMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i = ∑ j, (matD g.emap i j : ℝ) * x j :=
  rfl

/-! ### Certificate 1: reducibility -/

/-- Bitmask of the edges crossed by a path. -/
def maskOf (l : List L3) : ℕ := l.foldr (fun a m => m ||| 2 ^ eidx a.1) 0

lemma testBit_maskOf {l : List L3} {j : E3} (h : 0 < l.countP fun a => a.1 = j) :
    (maskOf l).testBit (eidx j) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [maskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    by_cases ha : a.1 = j
    · right; rw [ha]; exact Nat.testBit_two_pow_self
    · left
      rw [List.countP_cons_of_neg (by simpa using ha)] at h
      exact ih h

/-- Bitmask of all edges crossed by the image of some edge. -/
def maskAll (E : E3 → List L3) : ℕ := allE.foldr (fun e m => maskOf (E e) ||| m) 0

lemma testBit_maskAll (E : E3 → List L3) {i : E3} {k : ℕ} (h : (maskOf (E i)).testBit k = true) :
    (maskAll E).testBit k = true := by
  have key : ∀ L : List E3, i ∈ L →
      (L.foldr (fun e m => maskOf (E e) ||| m) 0).testBit k = true := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      intro hi
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl h
      · exact Or.inr (ih hi)
  exact key allE (mem_allE i)

/-- Every edge has its bit set in `m`. -/
def coverB (m : ℕ) : Bool := allE.all fun j => m.testBit (eidx j)

lemma coverB_eq_true (g : GraphMap (braceletGraph 3))
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    coverB (maskAll g.emap) = true := by
  simp only [coverB, List.all_eq_true]
  intro j _
  obtain ⟨k, hk0, hk⟩ := (isIrreducible_nat_iff _).mp hirr j j
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, -, hi⟩ := exists_last_edge _ hk
  exact testBit_maskAll g.emap (testBit_maskOf hi)

/-- One step of the forward closure. -/
def fwdStep (E : E3 → List L3) (C : ℕ) : ℕ :=
  allE.foldr (fun k m => if C.testBit (eidx k) then m ||| maskOf (E k) else m) C

/-- One step of the backward closure. -/
def bwdStep (E : E3 → List L3) (C : ℕ) : ℕ :=
  allE.foldr (fun k m => if maskOf (E k) &&& C != 0 then m ||| 2 ^ eidx k else m) C

/-- The edge set `C` (a bitmask) is closed under the transition digraph of `E`. -/
def closedB (E : E3 → List L3) (C : ℕ) : Bool :=
  allE.all fun k => !C.testBit (eidx k) || (maskOf (E k) ||| C) == C

lemma closedB_spec {E : E3 → List L3} {C : ℕ} (h : closedB E C = true)
    (k j : E3) (hk : C.testBit (eidx k) = true) (hkj : 0 < matD E k j) :
    C.testBit (eidx j) = true := by
  simp only [closedB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_iff_eq] at h
  have hk' := h k (mem_allE k)
  rw [hk] at hk'
  have hC := hk'.resolve_left (by simp)
  rw [← hC, Nat.testBit_or, testBit_maskOf hkj, Bool.true_or]

/-- `C` is a closed edge set containing some edge but missing another. -/
def properClosedB (E : E3 → List L3) (C : ℕ) : Bool :=
  allE.any (fun i => C.testBit (eidx i)) && allE.any (fun j => !C.testBit (eidx j)) &&
    closedB E C

/-- A closed proper edge set: the edges reachable from `a₀`, or those that cannot reach it. -/
def notIrrB (E : E3 → List L3) : Bool :=
  properClosedB E ((fwdStep E)^[5] 1) || properClosedB E (63 ^^^ (bwdStep E)^[5] 1)

lemma notIrrB_eq_false (g : GraphMap (braceletGraph 3))
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    notIrrB g.emap = false := by
  have hP : ∀ C, properClosedB g.emap C = false := by
    intro C
    rw [Bool.eq_false_iff]
    intro h
    simp only [properClosedB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    obtain ⟨⟨⟨i, -, hi⟩, j, -, hj⟩, hC⟩ := h
    have key : ∀ t (l : E3), 0 < (g.transitionMatrix ^ t) i l → C.testBit (eidx l) = true := by
      intro t
      induction t with
      | zero =>
        intro l hl
        rw [pow_zero, Matrix.one_apply] at hl
        split_ifs at hl with hil
        · exact hil ▸ hi
        · exact absurd hl (lt_irrefl 0)
      | succ t ih =>
        intro l hl
        obtain ⟨r, h1, h2⟩ := exists_last_edge _ hl
        exact closedB_spec hC r l (ih r h1) h2
    obtain ⟨k, -, hk⟩ := (isIrreducible_nat_iff _).mp hirr i j
    rw [key k j hk] at hj
    exact Bool.noConfusion hj
  simp only [notIrrB, hP, Bool.or_self]

/-! ### Certificate 2: an integer vector with ratio `1.279 > root3` -/

/-- One step of power iteration for `1 + matD E`. -/
def stepR (E : E3 → List L3) (v : List ℕ) : List ℕ :=
  allE.map fun i => v.getD (eidx i) 0 + mulD E (fun j => v.getD (eidx j) 0) i

/-- `(1 + M) ^ 8 *ᵥ 1`. -/
def vecR (E : E3 → List L3) : List ℕ := (stepR E)^[8] (List.replicate 6 1)

/-- `v` is a nonzero vector with `1.279 v ≤ M v`. -/
def CertR (E : E3 → List L3) (v : List ℕ) : Prop :=
  0 < v.getD 0 0 ∧ ∀ i ∈ allE, 12790 * v.getD (eidx i) 0 ≤ 10000 * mulD E (fun j => v.getD (eidx j) 0) i

instance (E : E3 → List L3) (v : List ℕ) : Decidable (CertR E v) :=
  inferInstanceAs (Decidable (0 < v.getD 0 0 ∧
    ∀ i ∈ allE, 12790 * v.getD (eidx i) 0 ≤ 10000 * mulD E (fun j => v.getD (eidx j) 0) i))

def certR (E : E3 → List L3) : Bool := decide (CertR E (vecR E))

lemma certR_sound (g : GraphMap (braceletGraph 3))
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h : certR g.emap = true) : root3 ≤ perronRoot g.transitionMatrix hirr := by
  have hc : CertR g.emap (vecR g.emap) := of_decide_eq_true h
  refine root3_lt.le.trans (le_perronRoot_of_le_mulVec _ hirr
    (fun j => ((vecR g.emap).getD (eidx j) 0 : ℝ)) _ (fun _ => Nat.cast_nonneg _) (0, true)
    (by exact_mod_cast hc.1) fun i => ?_)
  rw [mulVec_apply3]
  have hi : (12790 : ℝ) * ((vecR g.emap).getD (eidx i) 0 : ℕ) ≤
      10000 * (mulD g.emap (fun j => (vecR g.emap).getD (eidx j) 0) i : ℕ) := by
    exact_mod_cast hc.2 i (mem_allE i)
  have hm : ((mulD g.emap (fun j => (vecR g.emap).getD (eidx j) 0) i : ℕ) : ℝ) =
      ∑ j, (matD g.emap i j : ℝ) * ((vecR g.emap).getD (eidx j) 0 : ℝ) := by
    rw [mulD_eq]; push_cast; rfl
  rw [← hm]
  linarith

/-! ### Certificate 3: not a homotopy equivalence (mod 2 on `H₁`) -/

/-- If `z` is a cycle with an odd entry and `z A` is even, then `f` is not a homotopy
equivalence: `z A = 2 w`, `w = u A` for a cycle `u`, so `z = 2 u` by injectivity. -/
lemma not_he_of_even (f : GraphMap (braceletGraph 3)) (hf : f.IsHomotopyEquiv) (z : E3 → ℤ)
    (hz : z ∈ (braceletGraph 3).cycles) (j0 : E3) (hj0 : z j0 % 2 = 1)
    (hev : ∀ j, (z ᵥ* f.signedMatrix) j % 2 = 0) : False := by
  have hbij := f.cycles_bijOn hf
  set y := z ᵥ* f.signedMatrix with hy_def
  have hy : y ∈ (braceletGraph 3).cycles := hbij.mapsTo hz
  have bdry2 : ∀ w : E3 → ℤ, (braceletGraph 3).boundary ((2 : ℤ) • w) =
      (2 : ℤ) • (braceletGraph 3).boundary w := by
    intro w; ext v
    simp only [Graph.boundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  let w : E3 → ℤ := fun j => y j / 2
  have hyw : y = (2 : ℤ) • w := funext fun j =>
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hev j))).symm
  have hw : w ∈ (braceletGraph 3).cycles := by
    have h0 : (braceletGraph 3).boundary y = 0 := hy
    rw [hyw, bdry2] at h0
    show (braceletGraph 3).boundary w = 0
    ext v
    have := congrFun h0 v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    omega
  obtain ⟨u, hu, hu'⟩ := hbij.surjOn hw
  have h2u : (2 : ℤ) • u ∈ (braceletGraph 3).cycles := by
    show (braceletGraph 3).boundary _ = 0
    rw [bdry2, show (braceletGraph 3).boundary u = 0 from hu, smul_zero]
  have himg : ((2 : ℤ) • u) ᵥ* f.signedMatrix = z ᵥ* f.signedMatrix := by
    rw [Matrix.smul_vecMul]
    change (2 : ℤ) • (u ᵥ* f.signedMatrix) = y
    rw [show u ᵥ* f.signedMatrix = w from hu', hyw]
  have := hbij.injOn h2u hz himg
  have h := congrFun this j0
  simp only [Pi.smul_apply, smul_eq_mul] at h
  omega

/-- The signed count of edge `j` in a path. -/
def svD (l : List L3) (j : E3) : ℤ :=
  l.foldr (fun a s => (if a.1 = j then (if a.2 then 1 else -1) else 0) + s) 0

lemma svD_eq (l : List L3) (j : E3) : svD l j = (braceletGraph 3).signedVec l j := by
  induction l with
  | nil => simp [svD]
  | cons a l ih =>
    rw [Graph.signedVec_cons, Pi.add_apply, ← ih]
    simp only [svD, List.foldr_cons, Pi.add_apply]
    rcases a with ⟨x, b⟩
    by_cases hx : x = j
    · subst hx; cases b <;> simp
    · have : j ≠ x := Ne.symm hx
      cases b <;> simp [hx, Pi.single_apply, this]

def zList : List (List ℤ) :=
  [[1, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, -1], [1, 1, 2, 0, 0, -1],
   [0, 1, 0, 0, -1, 0], [1, 2, 1, 0, -1, 0], [0, 1, 1, 0, -1, -1],
   [1, 2, 2, 0, -1, -1], [1, 0, 0, -1, 0, 0], [2, 1, 1, -1, 0, 0],
   [1, 0, 1, -1, 0, -1], [2, 1, 2, -1, 0, -1], [1, 1, 0, -1, -1, 0],
   [2, 2, 1, -1, -1, 0], [1, 1, 1, -1, -1, -1], [2, 2, 2, -1, -1, -1]]

def zf (z : List ℤ) : E3 → ℤ := fun e => z.getD (eidx e) 0

theorem zList_spec : ∀ z ∈ zList, (braceletGraph 3).boundary (zf z) = 0 ∧
    ∃ j ∈ allE, zf z j % 2 = 1 := by
  decide +kernel

/-- `z A` is even, computed from the paths. -/
def evenB (E : E3 → List L3) (z : List ℤ) : Bool :=
  allE.all fun j => (allE.map fun i => zf z i * svD (E i) j).sum % 2 == 0

def notHEB (E : E3 → List L3) : Bool := zList.any (evenB E)

lemma notHEB_eq_false (g : GraphMap (braceletGraph 3)) (hf : g.IsHomotopyEquiv) :
    notHEB g.emap = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [notHEB, List.any_eq_true] at h
  obtain ⟨z, hz, hev⟩ := h
  obtain ⟨hcyc, j0, -, hj0⟩ := zList_spec z hz
  refine not_he_of_even g hf (zf z) hcyc j0 hj0 fun j => ?_
  simp only [evenB, List.all_eq_true, beq_iff_eq] at hev
  have := hev j (mem_allE j)
  rw [sum_allE] at this
  simpa [Matrix.vecMul, dotProduct, GraphMap.signedMatrix, svD_eq] using this

/-! ### Certificate 4: a backtracking iterate (not a train track) -/

def letterImgD (E : E3 → List L3) (a : L3) : List L3 :=
  if a.2 then E a.1 else FreeGroup.invRev (E a.1)

def iterD (E : E3 → List L3) (k : ℕ) (e : E3) : List L3 :=
  (fun l => l.flatMap (letterImgD E))^[k] [(e, true)]

def notTTB (E : E3 → List L3) : Bool :=
  [1, 2, 3, 4].any fun k => allE.any fun e => !chainB redRel3 (iterD E k e)

lemma notTTB_eq_false (g : GraphMap (braceletGraph 3)) (htt : g.IsTrainTrack) :
    notTTB g.emap = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [notTTB, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨k, -, e, -, he⟩ := h
  have ht : chainB redRel3 (iterD g.emap k e) = true := chainB_of_isReduced3 _ (htt k e)
  rw [he] at ht
  exact Bool.noConfusion ht

/-! ### Certificate 5: an exact vector over `ℕ[root3]` -/

def eigTable : List (List (List ℕ)) := [
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0], [1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 0], [1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0], [1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 1, 0], [0, 0, 0, 1, 1, 0], [1, 1, 0, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0]],
  [[0, 0, 0, 0, 0, 1], [1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]],
  [[0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
  [[0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]],
  [[0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0]],
  [[1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]]

/-- The value `c₀ + c₁ μ + ⋯ + c₅ μ⁵` of a coefficient list at `μ = root3`. -/
noncomputable def polyVal (c : List ℕ) : ℝ := ∑ t ∈ Finset.range 6, (c.getD t 0 : ℝ) * root3 ^ t

/-- Multiplication by `μ` on coefficients, using `μ⁶ = μ³ + μ + 1`. -/
def lamT (c : List ℕ) : List ℕ :=
  [c.getD 5 0, c.getD 0 0 + c.getD 5 0, c.getD 1 0, c.getD 2 0 + c.getD 5 0, c.getD 3 0,
    c.getD 4 0]

lemma root3_mul_polyVal (c : List ℕ) : root3 * polyVal c = polyVal (lamT c) := by
  have h := root3_spec.2
  simp only [polyVal, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (lamT c).getD 0 0 = c.getD 5 0 from rfl,
    show (lamT c).getD 1 0 = c.getD 0 0 + c.getD 5 0 from rfl,
    show (lamT c).getD 2 0 = c.getD 1 0 from rfl,
    show (lamT c).getD 3 0 = c.getD 2 0 + c.getD 5 0 from rfl,
    show (lamT c).getD 4 0 = c.getD 3 0 from rfl,
    show (lamT c).getD 5 0 = c.getD 4 0 from rfl]
  push_cast
  linear_combination (c.getD 5 0 : ℝ) * h

lemma polyVal_mono {c C : List ℕ} (h : ∀ t ∈ [0, 1, 2, 3, 4, 5], c.getD t 0 ≤ C.getD t 0) :
    polyVal c ≤ polyVal C := by
  have hr : 0 < root3 := by linarith [root3_spec.1]
  refine Finset.sum_le_sum fun t ht => ?_
  have : t ∈ [0, 1, 2, 3, 4, 5] := by simp at ht; simp; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h t this) (pow_pos hr t).le

def CertP (E : E3 → List L3) (V : E3 → List ℕ) : Prop :=
  (∃ t ∈ [0, 1, 2, 3, 4, 5], 0 < (V (0, true)).getD t 0) ∧
  ∀ i ∈ allE, ∀ t ∈ [0, 1, 2, 3, 4, 5],
    (lamT (V i)).getD t 0 ≤ mulD E (fun j => (V j).getD t 0) i

instance (E : E3 → List L3) (V : E3 → List ℕ) : Decidable (CertP E V) :=
  inferInstanceAs (Decidable ((∃ t ∈ [0, 1, 2, 3, 4, 5], 0 < (V (0, true)).getD t 0) ∧
    ∀ i ∈ allE, ∀ t ∈ [0, 1, 2, 3, 4, 5],
      (lamT (V i)).getD t 0 ≤ mulD E (fun j => (V j).getD t 0) i))

def certP (E : E3 → List L3) : Bool :=
  eigTable.any fun T => decide (CertP E fun j => T.getD (eidx j) [])

lemma certP_sound (g : GraphMap (braceletGraph 3))
    (hirr : (g.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h : certP g.emap = true) : root3 ≤ perronRoot g.transitionMatrix hirr := by
  simp only [certP, List.any_eq_true] at h
  obtain ⟨T, -, hT⟩ := h
  set V : E3 → List ℕ := fun j => T.getD (eidx j) []
  have hc : CertP g.emap V := of_decide_eq_true hT
  have hr : 0 < root3 := by linarith [root3_spec.1]
  let x : E3 → ℝ := fun j => polyVal (V j)
  have hx : ∀ j, 0 ≤ x j := fun j =>
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (pow_pos hr t).le
  have hx0 : 0 < x (0, true) := by
    obtain ⟨t, ht, hpos⟩ := hc.1
    have ht6 : t ∈ Finset.range 6 := by simp at ht ⊢; omega
    refine Finset.sum_pos' (fun s _ => mul_nonneg (Nat.cast_nonneg _) (pow_pos hr s).le)
      ⟨t, ht6, mul_pos (by exact_mod_cast hpos) (pow_pos hr t)⟩
  refine le_perronRoot_of_le_mulVec _ hirr x _ hx (0, true) hx0 fun i => ?_
  rw [mulVec_apply3]
  let C : List ℕ := (List.range 6).map fun t => mulD g.emap (fun j => (V j).getD t 0) i
  have hC : ∀ t ∈ [0, 1, 2, 3, 4, 5], C.getD t 0 = mulD g.emap (fun j => (V j).getD t 0) i := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [C]
  have hsum : ∑ j, (matD g.emap i j : ℝ) * x j = polyVal C := by
    simp only [x, polyVal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ∈ [0, 1, 2, 3, 4, 5] := by simp at ht ⊢; omega
    rw [hC t ht', mulD_eq]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, show root3 * x i = polyVal (lamT (V i)) from root3_mul_polyVal _]
  refine polyVal_mono fun t ht => ?_
  rw [hC t ht]
  exact hc.2 i (mem_allE i) t ht

/-! ### The enumeration -/

/-- For every candidate: not expanding, reducible, stretch `≥ root3`, not a homotopy
equivalence, or not a train track. -/
def tCheck (E : E3 → List L3) : Bool :=
  decide (lenSum E ≤ 6) || notIrrB E || certR E || notHEB E || notTTB E || certP E

/-- The vertex map `0 ↦ a, 1 ↦ b, 2 ↦ c`. -/
def phiOf (a b c : ZMod 3) (v : ZMod 3) : ZMod 3 := if v = 0 then a else if v = 1 then b else c

def candE (φ : ZMod 3 → ZMod 3) (e : E3) (m : ℕ) : List (List L3) :=
  cands3 (φ e.1) (φ (e.1 + 1)) m

def listE (L : List (List L3)) : E3 → List L3 := fun e => L.getD (eidx e) []

/-- Run `tCheck` on every covering candidate with vertex map `φ`, entry sum `≤ 9` and first two
images `l0`, `l1`. -/
def checkRest (φ : ZMod 3 → ZMod 3) (l0 l1 : List L3) : Bool :=
  (candE φ (2, true) (6 - l0.length - l1.length)).all fun l2 =>
  (candE φ (0, false) (7 - l0.length - l1.length - l2.length)).all fun l3 =>
  (candE φ (1, false) (8 - l0.length - l1.length - l2.length - l3.length)).all fun l4 =>
  (candE φ (2, false) (9 - l0.length - l1.length - l2.length - l3.length - l4.length)).all
    fun l5 =>
    !coverB (maskOf l0 ||| maskOf l1 ||| maskOf l2 ||| maskOf l3 ||| maskOf l4 ||| maskOf l5) ||
      tCheck (listE [l0, l1, l2, l3, l4, l5])

/-- The candidate first two images `(l0, l1)` for the vertex map `φ`. -/
def pairs (φ : ZMod 3 → ZMod 3) : List (List L3 × List L3) :=
  (candE φ (0, true) 4).flatMap fun l0 => (candE φ (1, true) (5 - l0.length)).map fun l1 => (l0, l1)

def checkPair (φ : ZMod 3 → ZMod 3) (p : List L3 × List L3) : Bool := checkRest φ p.1 p.2

/-- Run `tCheck` on every covering candidate with vertex map `φ` and entry sum `≤ 9`. -/
def checkPhi (φ : ZMod 3 → ZMod 3) : Bool := (pairs φ).all (checkPair φ)

/-! The kernel keeps every intermediate result until a declaration is finished, so the check of
one vertex map is split into segments of `pairs φ`, one declaration each (`Three/Check*.lean`),
and reassembled by `all_seg` and `all_end`. -/

lemma all_seg {α : Type*} (L : List α) (f : α → Bool) (a n : ℕ)
    (h1 : ((L.drop a).take n).all f = true) (h2 : (L.drop (a + n)).all f = true) :
    (L.drop a).all f = true := by
  rw [← List.take_append_drop n (L.drop a), List.all_append, h1, List.drop_drop, h2]
  rfl

lemma all_end {α : Type*} (L : List α) (f : α → Bool) (a : ℕ) (h : L.length ≤ a) :
    (L.drop a).all f = true := by
  rw [List.drop_eq_nil_of_le h]; rfl

lemma phiOf_vmap (g : GraphMap (braceletGraph 3)) :
    phiOf (g.vmap 0) (g.vmap 1) (g.vmap 2) = g.vmap := by
  funext v
  fin_cases v <;> rfl

end Search

end Bracelet
