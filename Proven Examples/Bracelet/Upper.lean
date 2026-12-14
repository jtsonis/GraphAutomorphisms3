import «Proven Examples».Barbell

open Matrix TrainTrack

/-!
# Bracelets: the optimal map (Lean 4)

The `n`-bracelet `2[0-1] 2[1-2] ⋯ 2[(n-1)-0]` is the `n`-cycle with every edge doubled. Here
`braceletGraph n` has vertices `ZMod n` and edges `(i, c)` from `i` to `i + 1`. Write `aᵢ = (i, true)`
and `bᵢ = (i, false)`. The rank is `n + 1`.

This file builds, for `n ≥ 3`, an irreducible train track map whose stretch factor is `root n`,
the root `> 1` of `xⁿ - x - 1`.

## The map

The vertices rotate, `i ↦ i + 1`. The edges are
`aᵢ ↦ aᵢ₊₁`, `bᵢ ↦ bᵢ₊₁` (`i ≠ n - 1`), `aₙ₋₁ ↦ b₀`, `bₙ₋₁ ↦ a₀ a₁ b̄₁`.

Its transition graph is the Hamiltonian cycle `a₀ → ⋯ → aₙ₋₁ → b₀ → ⋯ → bₙ₋₁ → a₀` plus the arcs
`bₙ₋₁ → a₁, b₁`. The Perron eigenvector is `aᵢ ↦ λ^i`, `bᵢ ↦ λ^(n+i)`. The last row reads
`λ^(2n) = 1 + λ + λ^(n+1)`, which holds because `λ^(2n) - λ^(n+1) - λ - 1 = (λⁿ - λ - 1)(λⁿ + 1)`.

## Proof techniques

* homotopy equivalence: an explicit inverse (`GraphMap.isHomotopyEquiv_of_inverse`),
  `a₀ ↦ bₙ₋₁ b₀ ā₀`, `b₀ ↦ aₙ₋₁`, `aᵢ ↦ aᵢ₋₁`, `bᵢ ↦ bᵢ₋₁`;
* train track: a phase in `ℤ/2n`, stored as `ZMod n × Bool`, that `Df` advances by one
  (`GraphMap.isTrainTrack_of_potential`);
* irreducibility: the Hamiltonian cycle;
* stretch factor: the explicit eigenvector (`perronRoot_unique`).
-/

namespace Bracelet

/-- The `n`-bracelet: vertices `ZMod n`, and two edges `(i, true)`, `(i, false)` from `i` to
`i + 1` for every `i`. -/
abbrev braceletGraph (n : ℕ) [NeZero n] : Graph where
  V := ZMod n
  E := ZMod n × Bool
  src e := e.1
  tgt e := e.1 + 1

/-! ## The stretch factor -/

section Root

/-- The stretch factor of the bracelets: the positive root of `xⁿ - x - 1`. -/
noncomputable def root (n : ℕ) : ℝ := Bouquet.posRoot (fun x => x ^ n - x - 1)

lemma root_spec {n : ℕ} (hn : 3 ≤ n) : 1 < root n ∧ root n ^ n = root n + 1 := by
  obtain ⟨h1, h0⟩ := RoseRoots.rose_matrix_perron_root n hn
  set r := RoseRoots.rosePerronRoot n hn
  have huniq : ∀ x : ℝ, 0 < x → x ^ n - x - 1 = 0 → x = r := by
    intro x hx h
    have hx1 : 1 ≤ x := by
      by_contra hlt
      have : x ^ n ≤ 1 := pow_le_one₀ hx.le (by linarith)
      linarith
    exact (RoseRoots.strictMonoOn_pow_sub_id hn).injOn hx1 h1.le
      (show x ^ n - x = r ^ n - r by linarith)
  rw [root, Barbell.posRoot_eq (p := fun x : ℝ => x ^ n - x - 1) (by linarith) h0 huniq]
  exact ⟨h1, by linarith⟩

end Root

/-! ## Arithmetic in `ZMod n` -/

section ZModFacts

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma natCast_ne_zero {k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hk h) (by omega)

omit [NeZero n] in
lemma one_ne_zero' (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  simpa using natCast_ne_zero (n := n) (k := 1) one_pos (by omega)

omit [NeZero n] in
lemma two_ne_zero' (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  simpa using natCast_ne_zero (n := n) (k := 2) two_pos (by omega)

lemma val_add_one_of_ne (hn : 2 ≤ n) {i : ZMod n} (h : i + 1 ≠ 0) : (i + 1).val = i.val + 1 := by
  have hlt := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  refine Nat.mod_eq_of_lt (lt_of_le_of_ne (by omega) fun heq => h ?_)
  rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add_one, heq, ZMod.natCast_self]

lemma val_of_add_one_eq_zero (hn : 2 ≤ n) {i : ZMod n} (h : i + 1 = 0) : i.val = n - 1 := by
  have hlt := ZMod.val_lt i
  have := congrArg ZMod.val h
  rw [ZMod.val_add, ZMod.val_one'' (by omega), ZMod.val_zero] at this
  have hle : i.val + 1 ≤ n := hlt
  rcases Nat.lt_or_ge (i.val + 1) n with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at this; omega
  · omega

end ZModFacts

/-! ## The optimal map and its inverse -/

section Map

variable (n : ℕ) [NeZero n]

/-- Edge images of the optimal map: `(i, c) ↦ (i + 1, c)` for `i + 1 ≠ 0`, `aₙ₋₁ ↦ b₀`,
`bₙ₋₁ ↦ a₀ a₁ b̄₁`. -/
def img : (braceletGraph n).E → List (braceletGraph n).Letter
  | (i, c) =>
    if i + 1 = 0 then
      if c then [((0, false), true)]
      else [((0, true), true), ((1, true), true), ((1, false), false)]
    else [((i + 1, c), true)]

def fmap : GraphMap (braceletGraph n) where
  vmap v := v + 1
  emap := img n
  isPath := by
    rintro ⟨i, c⟩
    simp only [img]
    split_ifs with h hc
    · simp [Graph.start, Graph.finish, h]
    · simp [Graph.start, Graph.finish, h]
    · simp [Graph.start, Graph.finish]
  ne_nil := by
    rintro ⟨i, c⟩; simp only [img]; split_ifs <;> simp
  isReduced := by
    rintro ⟨i, c⟩; simp only [img]; split_ifs <;> simp [FreeGroup.IsReduced]

/-- Edge images of the homotopy inverse: `(i, c) ↦ (i - 1, c)` for `i ≠ 0`, `a₀ ↦ bₙ₋₁ b₀ ā₀`,
`b₀ ↦ aₙ₋₁`. -/
def invImg : (braceletGraph n).E → List (braceletGraph n).Letter
  | (i, c) =>
    if i = 0 then
      if c then [((-1, false), true), ((0, false), true), ((0, true), false)]
      else [((-1, true), true)]
    else [((i - 1, c), true)]

def finv : GraphMap (braceletGraph n) where
  vmap v := v - 1
  emap := invImg n
  isPath := by
    rintro ⟨i, c⟩
    simp only [invImg]
    split_ifs with h hc
    · subst h; simp [Graph.start, Graph.finish]
    · subst h; simp [Graph.start, Graph.finish]
    · simp [Graph.start, Graph.finish]
  ne_nil := by
    rintro ⟨i, c⟩; simp only [invImg]; split_ifs <;> simp
  isReduced := by
    rintro ⟨i, c⟩; simp only [invImg]; split_ifs <;> simp [FreeGroup.IsReduced]

variable {n} (hn : 3 ≤ n)

local notation "o" => FreeGroup.of

lemma fmap_of (i : ZMod n) (c : Bool) (h : i + 1 ≠ 0) :
    (fmap n).freeHom (o (i, c)) = o (i + 1, c) :=
  Barbell.hom_single _ _ _ (by simp [fmap, img, h])

lemma fmap_a_last : (fmap n).freeHom (o (-1, true)) = o (0, false) :=
  Barbell.hom_single _ _ _ (by simp [fmap, img])

lemma fmap_b_last :
    (fmap n).freeHom (o (-1, false)) = o (0, true) * o (1, true) * (o (1, false))⁻¹ := by
  rw [Barbell.freeHom_of, Barbell.mk_eq_prod]; simp [fmap, img, mul_assoc]

lemma finv_of (i : ZMod n) (c : Bool) (h : i ≠ 0) :
    (finv n).freeHom (o (i, c)) = o (i - 1, c) :=
  Barbell.hom_single _ _ _ (by simp [finv, invImg, h])

lemma finv_a0 :
    (finv n).freeHom (o (0, true)) = o (-1, false) * o (0, false) * (o (0, true))⁻¹ := by
  rw [Barbell.freeHom_of, Barbell.mk_eq_prod]; simp [finv, invImg, mul_assoc]

lemma finv_b0 : (finv n).freeHom (o (0, false)) = o (-1, true) :=
  Barbell.hom_single _ _ _ (by simp [finv, invImg])

include hn in
lemma fmap_left_inv (x : FreeGroup (braceletGraph n).E) :
    (finv n).freeHom ((fmap n).freeHom x) = x := by
  have h1 := one_ne_zero' (n := n) (by omega)
  have hcomp : (finv n).freeHom.comp (fmap n).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ⟨i, c⟩
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : i + 1 = 0
    · have hi : i = -1 := eq_neg_of_add_eq_zero_left h
      subst hi
      cases c
      · rw [fmap_b_last, map_mul, map_mul, map_inv, finv_a0, finv_of _ _ h1, finv_of _ _ h1,
          sub_self]
        group
      · rw [fmap_a_last, finv_b0]
    · rw [fmap_of _ _ h, finv_of _ _ h, add_sub_cancel_right]
  simpa using DFunLike.congr_fun hcomp x

include hn in
lemma fmap_right_inv (x : FreeGroup (braceletGraph n).E) :
    (fmap n).freeHom ((finv n).freeHom x) = x := by
  have h1 := one_ne_zero' (n := n) (by omega)
  have h01 : (0 : ZMod n) + 1 ≠ 0 := by rwa [zero_add]
  have hcomp : (fmap n).freeHom.comp (finv n).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ⟨i, c⟩
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases h : i = 0
    · subst h
      cases c
      · rw [finv_b0, fmap_a_last]
      · rw [finv_a0, map_mul, map_mul, map_inv, fmap_b_last, fmap_of _ _ h01, fmap_of _ _ h01,
          zero_add]
        group
    · rw [finv_of _ _ h, fmap_of _ _ (by rwa [sub_add_cancel]), sub_add_cancel]
  simpa using DFunLike.congr_fun hcomp x

include hn in
theorem fmap_isHomotopyEquiv : (fmap n).IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse _ (finv n) (fun v => by simp [fmap, finv])
    (fmap_left_inv hn) (fmap_right_inv hn)

/-! ### Train track: a phase in `ℤ/2n` -/

/-- The phase of a direction, in `ℤ/2n` stored as `ZMod n × Bool` (`(j, t)` is `j` or `j + n`):
`aᵢ⁺ ↦ i`, `bᵢ⁺ ↦ i + n`, `bᵢ⁻ ↦ i + 1`, `aᵢ⁻ ↦ i + 1 + n`. -/
def phase : (braceletGraph n).Letter → ZMod n × Bool
  | ((i, c), true) => (i, !c)
  | ((i, c), false) => (i + 1, if c then decide (i + 1 ≠ 0) else decide (i + 1 = 0))

/-- Adding one in `ℤ/2n`. -/
def shift (x : ZMod n × Bool) : ZMod n × Bool :=
  (x.1 + 1, if x.1 + 1 = 0 then !x.2 else x.2)

omit [NeZero n] in
lemma shift_injective : Function.Injective (shift (n := n)) := by
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  simp only [shift, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl, h⟩ := h
  split_ifs at h
  · simp_all
  · simp_all

include hn in
lemma phase_Df (d : (braceletGraph n).Letter) :
    phase ((fmap n).Df d) = shift (phase d) := by
  have h1 := one_ne_zero' (n := n) (by omega)
  obtain ⟨⟨i, c⟩, s⟩ := d
  by_cases h : i + 1 = 0
  · have hi : i = -1 := eq_neg_of_add_eq_zero_left h
    subst hi
    cases c <;> cases s <;>
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, fmap, img, FreeGroup.invRev,
        phase, shift, h1]
  · cases s
    · cases c <;>
        simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, fmap, img, h,
          FreeGroup.invRev, phase, shift]
    · simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, fmap, img, h, phase, shift]

include hn in
theorem fmap_isTrainTrack : (fmap n).IsTrainTrack := by
  have h1 := one_ne_zero' (n := n) (by omega)
  refine GraphMap.isTrainTrack_of_potential phase shift shift_injective (phase_Df hn)
    fun ⟨i, c⟩ => ?_
  simp only [fmap, img]
  split_ifs
  · simp
  · simp [phase, h1]
  · simp

/-! ### Irreducibility -/

lemma fmap_pos {x y : (braceletGraph n).E} {b : Bool} (h : (y, b) ∈ (fmap n).emap x) :
    0 < (fmap n).transitionMatrix x y :=
  List.countP_pos_iff.mpr ⟨_, h, by simp⟩

include hn in
/-- The transition graph contains the Hamiltonian cycle
`a₀ → a₁ → ⋯ → aₙ₋₁ → b₀ → ⋯ → bₙ₋₁ → a₀`. -/
theorem fmap_irreducible :
    ((fmap n).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen]
  set R := fun a b => 0 < (fmap n).transitionMatrix a b
  have step : ∀ (i : ZMod n) (c : Bool), i + 1 ≠ 0 → R (i, c) (i + 1, c) :=
    fun i c h => fmap_pos (b := true) (by simp [fmap, img, h])
  have stepA : R (-1, true) (0, false) := fmap_pos (b := true) (by simp [fmap, img])
  have stepB : R (-1, false) (0, true) := fmap_pos (b := true) (by simp [fmap, img])
  -- along a row
  have fromZero : ∀ (c : Bool) (k : ℕ), k < n →
      Relation.ReflTransGen R (0, c) ((k : ZMod n), c) := by
    intro c k
    induction k with
    | zero => intro _; simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hne : (k : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_add_one]; exact natCast_ne_zero (by omega) hk
      rw [Nat.cast_add_one]
      exact (ih (by omega)).tail (step _ _ hne)
  have fromZero' : ∀ (c : Bool) (i : ZMod n), Relation.ReflTransGen R (0, c) (i, c) := by
    intro c i
    have := fromZero c i.val (ZMod.val_lt i)
    rwa [ZMod.natCast_zmod_val] at this
  have hlast : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega),
      ZMod.natCast_self]
  have toLast : ∀ (c : Bool) (k : ℕ), k < n →
      Relation.ReflTransGen R (((n - 1 - k : ℕ) : ZMod n), c) (-1, c) := by
    intro c k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, hlast]
    | succ k ih =>
      intro hk
      have heq : ((n - 1 - (k + 1) : ℕ) : ZMod n) + 1 = ((n - 1 - k : ℕ) : ZMod n) := by
        rw [← Nat.cast_add_one]; congr 1; omega
      have hne : ((n - 1 - (k + 1) : ℕ) : ZMod n) + 1 ≠ 0 := by
        rw [heq]; exact natCast_ne_zero (by omega) (by omega)
      refine Relation.ReflTransGen.head (step _ _ hne) ?_
      rw [heq]; exact ih (by omega)
  have toLast' : ∀ (c : Bool) (i : ZMod n), Relation.ReflTransGen R (i, c) (-1, c) := by
    intro c i
    have := toLast c (n - 1 - i.val) (by omega)
    rwa [show n - 1 - (n - 1 - i.val) = i.val by have := ZMod.val_lt i; omega,
      ZMod.natCast_zmod_val] at this
  -- `a₀` reaches everything, and everything reaches `a₀`
  have toA0 : ∀ x, Relation.ReflTransGen R x (0, true) := by
    rintro ⟨i, c⟩
    cases c
    · exact (toLast' false i).tail stepB
    · exact ((toLast' true i).tail stepA).trans ((toLast' false 0).tail stepB)
  have fromA0 : ∀ x, Relation.ReflTransGen R (0, true) x := by
    rintro ⟨i, c⟩
    cases c
    · exact ((toLast' true 0).tail stepA).trans (fromZero' false i)
    · exact fromZero' true i
  have h01 : (0 : ZMod n) + 1 ≠ 0 := by
    rw [zero_add]; exact one_ne_zero' (by omega)
  intro x z
  have hz : Relation.ReflTransGen R ((0 : ZMod n) + 1, true) z := by
    rw [zero_add]
    exact (toA0 _).trans (fromA0 z)
  exact (Relation.TransGen.tail' (toA0 x) (step 0 true h01)).trans_left hz

/-- The optimal map has stretch factor `root n`: the eigenvector is `aᵢ ↦ λ^i`, `bᵢ ↦ λ^(n+i)`. -/
theorem fmap_perronRoot :
    perronRoot (fmap n).transitionMatrix (fmap_irreducible hn) = root n := by
  obtain ⟨hr1, hr⟩ := root_spec hn
  set r := root n
  have hr0 : 0 < r := by linarith
  have h1 := one_ne_zero' (n := n) (by omega)
  let v : (braceletGraph n).E → ℝ := fun e => if e.2 then r ^ e.1.val else r ^ (n + e.1.val)
  refine (perronRoot_unique _ _ v r (fun x => ?_) (fun h => ?_) (funext fun x => ?_)).symm
  · simp only [v]; split_ifs <;> positivity
  · have := congrFun h (0, true); simp [v] at this
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ y, ((fmap n).transitionMatrix x y : ℝ) * v y = r * v x
    simp only [GraphMap.transitionMatrix, Bouquet.sum_countP_mul]
    obtain ⟨i, c⟩ := x
    by_cases h : i + 1 = 0
    · have hv := val_of_add_one_eq_zero (by omega) h
      have hi : i = -1 := eq_neg_of_add_eq_zero_left h
      cases c
      · simp [fmap, img, h, v, hv, ZMod.val_one'' (show n ≠ 1 by omega)]
        have hA : r ^ (n + (n - 1)) * r = r ^ n * r ^ n := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have hB : r ^ (n + 1) = r ^ n * r := pow_succ r n
        linear_combination hB - hA - (r ^ n + 1) * hr
      · simp [fmap, img, h, v, hv]
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    · simp [fmap, img, h, v, val_add_one_of_ne (by omega) h]
      cases c <;> simp <;> ring

include hn in
theorem fmap_irreducibleTrainTrack : (fmap n).IsIrreducibleTrainTrack where
  homotopyEquiv := fmap_isHomotopyEquiv hn
  trainTrack := fmap_isTrainTrack hn
  irreducible := fmap_irreducible hn
  expanding := by rw [fmap_perronRoot hn]; exact (root_spec hn).1

include hn in
/-- **Upper bound.** For `n ≥ 3` the `n`-bracelet has an irreducible train track map with stretch
factor `root n`, the root `> 1` of `xⁿ - x - 1`. -/
theorem bracelet_upper :
    ∃ (f : GraphMap (braceletGraph n)) (hf : f.IsIrreducibleTrainTrack),
      f.stretchFactor hf = root n :=
  ⟨fmap n, fmap_irreducibleTrainTrack hn, fmap_perronRoot hn⟩

end Map

end Bracelet
