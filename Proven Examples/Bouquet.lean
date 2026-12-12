import BestvinaHandel.Existence
import «Proven Examples».RoseTheorem
import «Proven Examples».OnionTheorem

open Matrix TrainTrack

/-!
# Bouquet Theorem (Lean 4)

## The graph

The `n`-bouquet has vertices `0` and `1`, `n` loops at `0` and two edges from `0` to `1`: the
website's edge list `0-0 ⋯ 0-0 0-1 0-1` (`n` loops first). Its fundamental group is free of rank
`n + 1`. For `n = 0` (two parallel edges, rank `1`) there is no expanding map, so the theorems
assume `1 ≤ n`.

## The minimum

For `1 ≤ n`, the minimum stretch factor of an irreducible train track map of the `n`-bouquet is
the positive root of the rose polynomial `x^(n+1) - x - 1`, i.e. the same as for the rose of the
same rank `n + 1` (`RoseTheorem`). For example `n = 1` gives the golden ratio and `n = 8` gives the
root `1.0850702…` of `x^9 - x - 1`. This agrees with the computer search for `n = 1, …, 8`.

## Main statements

* `Bouquet.bouquet_isValid_of_irreducibleTrainTrack` : transition matrices of irreducible train
  track maps are valid (`IsValidBouquetTransition`)
* `Bouquet.bouquet_minimal_perron_root` : no valid matrix has Perron root below the minimum
* `Bouquet.bouquetStretch_eq_rosePerronRoot` : for `2 ≤ n` the minimum is
  `RoseRoots.rosePerronRoot (n + 1)`
* `Bouquet.bouquet_min_stretchFactor` : **the problem statement** — the minimum is attained by a
  train track map and no irreducible train track map does better.
* `Bouquet.charpoly_ne_of_lt`, `Bouquet.trainTrack_charpoly_ne_four` : no valid matrix has
  characteristic polynomial `x^(n+2) - q(x)` with `q(x) < x² + x` for `x > 1`; in particular not
  `x^(n+2) - 2`, `x^(n+2) - x - 1`, `x^(n+2) - 2x` or `x^(n+2) - x² - 1`.

## Proof of the lower bound

Let `u` be the left Perron eigenvector of a valid matrix `M`, with Perron root `ρ`.
* `stem_weights_eq` : `u` gives the two stems the same weight. The rows of every power `M^k`
  cross the two stems equally often up to `2` (field `balanced`), while `u M^k = ρ^k u` and
  `ρ > 1`.
* `collapse` : collapse the stem `inr 1` (a valence-two homotopy, Bestvina–Handel Lemma 1.13).
  The result is an `(n + 1) × (n + 1)` matrix on the rose of rank `n + 1`, and `u`, restricted,
  is a positive left eigenvector of it for `ρ` (`collapse_left_eigen`). The abelianization
  restricted to the cycle space is unimodular and bounded by the collapsed matrix
  (`collapse_abelianization`).
* `irreducible_or_two_le_pow` : either the collapsed matrix is irreducible, so it is a valid rose
  matrix with Perron root `ρ` and the Rose theorem (or `two_by_two` for `n = 1`) applies, or a
  proper class carries `ρ` and Ham–Song gives `ρ^n ≥ 2`, which is more than enough.

## The field `balanced`

The original statement of `bouquet_minimal_perron_root` omitted the field `balanced`, and was
false without it: for `n = 1` the matrix with rows `(0, 1, 1)`, `(0, 0, 2)`, `(1, 0, 0)` (loop,
`inr 0`, `inr 1`) satisfies all other fields, with `A` the matrix with rows `(0, 1, -1)`,
`(0, 0, 0)`, `(1, 0, 0)`, but its Perron root `1.5213…` (the root of `x^3 - x - 2`) is below the
golden ratio. It is not a transition matrix of a train track map: `inr 0` would map to a path
crossing `inr 1` twice and nothing else, which backtracks. The field `balanced` holds for every
train track map (`bouquet_isValid_of_irreducibleTrainTrack`): in a reduced path every visit to
the vertex `1` enters by one stem and leaves by the other (`abs_stemDiff_le_two`).
-/

namespace Bouquet

/-! ## The bouquet graph -/

/-- The `n`-bouquet: vertices `false` (= 0) and `true` (= 1); `n` loops `inl i` at `0` and two
edges `inr j` from `0` to `1`. -/
abbrev bouquet (n : ℕ) : Graph where
  V := Bool
  E := Fin n ⊕ Fin 2
  src _ := false
  tgt e := e.isRight

instance {n : ℕ} : Nonempty (bouquet n).E := ⟨Sum.inr 0⟩

/-- How many times row `i` of `M` crosses the two `0-1` edges (the stem): the number of `0-1`
letters in `f(eᵢ)`. -/
def stemCount {n : ℕ} (M : Matrix (bouquet n).E (bouquet n).E ℕ) (i : (bouquet n).E) : ℕ :=
  M i (Sum.inr 0) + M i (Sum.inr 1)

/-! ## Valid transition matrices -/

/-- Conditions satisfied by the transition matrix `M` of every irreducible expanding train track
map of the `n`-bouquet (`bouquet_isValid_of_irreducibleTrainTrack`). Row convention: `M i j` is
the number of times `f(eᵢ)` crosses `eⱼ`.

* `irreducible`, `expanding`: as for the rose and the onion.
* `abelianization`: there is an integer matrix `A` (the induced chain map) with `|A i j| ≤ M i j`
  and `M i j ≡ A i j (mod 2)` that maps the cycle space bijectively to itself (a homotopy
  equivalence induces an automorphism of `H₁`). Unlike the onion, the determinant of `A` itself
  need not be `±1`: optimal maps may send both vertices to `0` (the website's `phi=0,0`).
* `loop_even`: a loop goes to a closed path, which crosses the stem an even number of times.
* `stem_parity`: both `0-1` edges go to paths from `f(0)` to `f(1)`, so the two stem rows cross
  the stem with the same parity.
* `balanced`: every row of every power `M^k` crosses the two `0-1` edges equally often, up to
  `2`. The edge paths `f^k(eᵢ)` of a train track map are reduced, and a reduced path enters and
  leaves the vertex `1` by different stems. Without this field the lower bound fails (see the
  module docstring). -/
structure IsValidBouquetTransition (n : ℕ) (M : Matrix (bouquet n).E (bouquet n).E ℕ) :
    Prop where
  irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot M irreducible
  abelianization :
    ∃ A : Matrix (bouquet n).E (bouquet n).E ℤ,
      Set.BijOn (fun c => Matrix.vecMul c A) (bouquet n).cycles (bouquet n).cycles ∧
      ∀ i j, |A i j| ≤ (M i j : ℤ) ∧ Even ((M i j : ℤ) - |A i j|)
  loop_even : ∀ i : Fin n, Even (stemCount M (Sum.inl i))
  stem_parity : stemCount M (Sum.inr 0) % 2 = stemCount M (Sum.inr 1) % 2
  balanced : ∀ k i, (M ^ k) i (Sum.inr 0) ≤ (M ^ k) i (Sum.inr 1) + 2 ∧
    (M ^ k) i (Sum.inr 1) ≤ (M ^ k) i (Sum.inr 0) + 2

/-! ## The minimum -/

/-- The positive root of `p` (for the polynomial below there is exactly one, by Descartes' rule of
signs). -/
noncomputable def posRoot (p : ℝ → ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ p x = 0}

/-- The rose polynomial `x^(n+1) - x - 1`. -/
def rosePoly (n : ℕ) (x : ℝ) : ℝ := x ^ (n + 1) - x - 1

/-- The minimum stretch factor of the `n`-bouquet. -/
noncomputable def bouquetStretch (n : ℕ) : ℝ := posRoot (rosePoly n)

section Roots

variable {n : ℕ}

lemma rosePoly_lt (hn : 1 ≤ n) {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    rosePoly n x < rosePoly n y := by
  have h := OnionTheorem.nat_mul_sub_le_pow_sub hx hxy.le (n + 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h
  unfold rosePoly
  nlinarith

lemma rosePoly_neg_of_le_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : rosePoly n x < 0 := by
  have : x ^ (n + 1) ≤ x := by
    calc x ^ (n + 1) = x * x ^ n := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.le hx1) hx.le
      _ = x := by ring
  unfold rosePoly; linarith

lemma exists_rosePoly_root (hn : 1 ≤ n) : ∃ r : ℝ, 1 < r ∧ rosePoly n r = 0 := by
  have hcont : ContinuousOn (rosePoly n) (Set.Icc 1 2) := by
    unfold rosePoly; fun_prop
  have h1 : rosePoly n 1 = -1 := by simp [rosePoly]
  have h2 : 0 ≤ rosePoly n 2 := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold rosePoly; nlinarith
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
    (show (0 : ℝ) ∈ Set.Icc (rosePoly n 1) (rosePoly n 2) from ⟨by rw [h1]; norm_num, h2⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 fun h => ?_, hr0⟩
  rw [← h, h1] at hr0; norm_num at hr0

lemma posRoot_set_eq (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r) (hr0 : rosePoly n r = 0) :
    {x : ℝ | 0 < x ∧ rosePoly n x = 0} = {r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hx0⟩
    have hx1 : 1 < x := by
      by_contra h
      exact absurd hx0 (rosePoly_neg_of_le_one hx (not_lt.mp h)).ne
    rcases lt_trichotomy x r with h | h | h
    · have := rosePoly_lt hn hx1.le h; linarith
    · exact h
    · have := rosePoly_lt hn hr.le h; linarith
  · rintro rfl; exact ⟨by linarith, hr0⟩

lemma bouquetStretch_eq (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r) (hr0 : rosePoly n r = 0) :
    bouquetStretch n = r := by
  rw [bouquetStretch, posRoot, posRoot_set_eq hn hr hr0, csInf_singleton]

lemma bouquetStretch_spec (hn : 1 ≤ n) :
    1 < bouquetStretch n ∧ bouquetStretch n ^ (n + 1) = bouquetStretch n + 1 := by
  obtain ⟨r, hr, hr0⟩ := exists_rosePoly_root hn
  rw [bouquetStretch_eq hn hr hr0]
  exact ⟨hr, by unfold rosePoly at hr0; linarith⟩

/-- The key comparison: any `x ≥ 1` with `x + 1 ≤ x ^ (n + 1)` is at least `bouquetStretch n`. -/
lemma bouquetStretch_le (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) (h : x + 1 ≤ x ^ (n + 1)) :
    bouquetStretch n ≤ x := by
  obtain ⟨hr, hr0⟩ := bouquetStretch_spec hn
  by_contra hlt
  have := rosePoly_lt hn hx (not_le.mp hlt)
  unfold rosePoly at this; linarith

/-- For `2 ≤ n` the minimum is the rose root of rank `n + 1`. -/
theorem bouquetStretch_eq_rosePerronRoot (hn : 2 ≤ n) :
    bouquetStretch n = RoseRoots.rosePerronRoot (n + 1) (by omega) := by
  obtain ⟨h1, h2⟩ := RoseRoots.rose_matrix_perron_root (n + 1) (by omega)
  exact bouquetStretch_eq (by omega) h1 (by unfold rosePoly; linarith)

end Roots

section Paths

variable {n : ℕ}

/-- The number of `0-1` edge `inr 0` letters minus the number of `inr 1` letters. -/
def stemDiff (l : List (bouquet n).Letter) : ℤ :=
  (l.countP (fun a => a.1 = Sum.inr 0) : ℤ) - l.countP (fun a => a.1 = Sum.inr 1)

@[simp] lemma stemDiff_nil : stemDiff ([] : List (bouquet n).Letter) = 0 := by simp [stemDiff]

lemma stemDiff_cons (a : (bouquet n).Letter) (l : List (bouquet n).Letter) :
    stemDiff (a :: l) = stemDiff l +
      ((if a.1 = Sum.inr 0 then 1 else 0) - (if a.1 = Sum.inr 1 then 1 else 0)) := by
  simp only [stemDiff, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> push_cast <;> ring

lemma start_inl (x : Fin n) (b : Bool) : (bouquet n).start (Sum.inl x, b) = false := by
  cases b <;> rfl
lemma finish_inl (x : Fin n) (b : Bool) : (bouquet n).finish (Sum.inl x, b) = false := by
  cases b <;> rfl
lemma start_inr (j : Fin 2) (b : Bool) : (bouquet n).start (Sum.inr j, b) = !b := by
  cases b <;> rfl
lemma finish_inr (j : Fin 2) (b : Bool) : (bouquet n).finish (Sum.inr j, b) = b := by
  cases b <;> rfl

/-- A reduced path starting at `0` crosses the two `0-1` edges equally often, up to one. -/
lemma abs_stemDiff_le_one : ∀ (N : ℕ) (l : List (bouquet n).Letter) (w : Bool), l.length ≤ N →
    (bouquet n).IsPath false w l → FreeGroup.IsReduced l → |stemDiff l| ≤ 1
  | _, [], _, _, _, _ => by simp
  | 0, _ :: _, _, hl, _, _ => by simp at hl
  | N + 1, a :: l, w, hl, hp, hr => by
    obtain ⟨hs, hp'⟩ := hp
    rcases a with ⟨x | j, b⟩
    · rw [finish_inl] at hp'
      have := abs_stemDiff_le_one N l w (by simp at hl; omega) hp' hr.tail
      rw [stemDiff_cons]; simpa using this
    · rw [start_inr] at hs
      cases b
      · simp at hs
      · rw [finish_inr] at hp'
        cases l with
        | nil => rw [stemDiff_cons]; fin_cases j <;> simp
        | cons c l' =>
          obtain ⟨hs2, hp2⟩ := hp'
          rcases c with ⟨y | k, b2⟩
          · rw [start_inl] at hs2; simp at hs2
          · rw [start_inr] at hs2
            cases b2
            · rw [finish_inr] at hp2
              have hjk : j ≠ k := by
                rintro rfl
                have := List.rel_of_isChain_cons_cons hr
                simp at this
              have := abs_stemDiff_le_one N l' w (by simp at hl; omega) hp2 hr.tail.tail
              rw [stemDiff_cons, stemDiff_cons]
              fin_cases j <;> fin_cases k <;> simp_all
            · simp at hs2

/-- A reduced path crosses the two `0-1` edges equally often, up to two. -/
lemma abs_stemDiff_le_two {u w : Bool} {l : List (bouquet n).Letter}
    (hp : (bouquet n).IsPath u w l) (hr : FreeGroup.IsReduced l) : |stemDiff l| ≤ 2 := by
  cases u
  · exact (abs_stemDiff_le_one _ l w le_rfl hp hr).trans (by norm_num)
  · cases l with
    | nil => simp
    | cons a l =>
      obtain ⟨hs, hp'⟩ := hp
      rcases a with ⟨x | j, b⟩
      · rw [start_inl] at hs; simp at hs
      · rw [start_inr] at hs
        cases b
        · rw [finish_inr] at hp'
          have := abs_stemDiff_le_one _ l w le_rfl hp' hr.tail
          rw [stemDiff_cons]
          fin_cases j <;> simp <;> rw [abs_le] at this ⊢ <;> constructor <;> linarith [this.1, this.2]
        · simp at hs

/-- Parity of the number of `0-1` letters of a path. -/
lemma stem_parity_of_isPath : ∀ {u w : Bool} {l : List (bouquet n).Letter},
    (bouquet n).IsPath u w l →
      (l.countP (fun a => a.1 = Sum.inr 0) + l.countP (fun a => a.1 = Sum.inr 1)) % 2 =
        if u = w then 0 else 1
  | u, w, [], hp => by simp at hp; simp [hp]
  | u, w, a :: l, hp => by
    obtain ⟨hs, hp'⟩ := hp
    have ih := stem_parity_of_isPath hp'
    rcases a with ⟨x | j, b⟩
    · rw [start_inl] at hs; rw [finish_inl] at ih
      subst hs
      simp only [List.countP_cons, decide_eq_true_eq]
      simpa using ih
    · rw [start_inr] at hs; rw [finish_inr] at ih
      subst hs
      simp only [List.countP_cons, decide_eq_true_eq]
      fin_cases j <;> cases b <;> cases w <;> simp at ih ⊢ <;> omega

end Paths

/-! ### Powers of the transition matrix -/

lemma sum_map_eq_sum_countP {E : Type*} [Fintype E] [DecidableEq E] (l : List (E × Bool))
    (h : E → ℕ) : (l.map fun a => h a.1).sum = ∑ x, l.countP (fun a => a.1 = x) * h x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, decide_eq_true_eq, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring

lemma transitionMatrix_pow_apply {G : Graph} (f : GraphMap G) (k : ℕ) (e e' : G.E) :
    (f.transitionMatrix ^ k) e e' = (f.iterate k e).countP (fun a => a.1 = e') := by
  induction k generalizing e' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, GraphMap.iterate, Function.iterate_zero, id,
      List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, GraphMap.iterate_succ, ← GraphMap.toPathMap_mapPath,
      PathMap.countP_mapPath]
    have := sum_map_eq_sum_countP (f.iterate k e) (fun x => f.transitionMatrix x e')
    exact (Finset.sum_congr rfl fun x _ => by rw [ih]).trans this.symm

lemma isPath_iterate {G : Graph} (f : GraphMap G) (k : ℕ) (e : G.E) :
    G.IsPath (f.vmap^[k] (G.src e)) (f.vmap^[k] (G.tgt e)) (f.iterate k e) := by
  induction k with
  | zero => simp [GraphMap.iterate, Graph.start, Graph.finish]
  | succ k ih =>
    rw [GraphMap.iterate_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact f.isPath_mapPath ih

section Dichotomy

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- A nonnegative integer matrix with a positive left eigenvector for an eigenvalue `μ > 1` is
irreducible, or else `μ ^ (card κ - 1) ≥ 2`: some proper initial class carries the eigenvalue,
and Ham–Song applies to it. -/
theorem irreducible_or_two_le_pow (B : Matrix κ κ ℕ) (u : κ → ℝ) (hu : ∀ x, 0 < u x) (μ : ℝ)
    (hμ : 1 < μ) (heig : ∀ y, ∑ x, u x * B x y = μ * u y) :
    (B.map (Nat.cast : ℕ → ℝ)).IsIrreducible ∨ 2 ≤ μ ^ (Fintype.card κ - 1) := by
  classical
  let R : κ → κ → Prop := fun x y => 0 < B x y
  let P : Finset κ → Prop := fun T => T.Nonempty ∧ ∀ x y, 0 < B x y → y ∈ T → x ∈ T
  have hPuniv : P Finset.univ := ⟨Finset.univ_nonempty, fun _ _ _ _ => Finset.mem_univ _⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPuniv⟩⟩
  obtain ⟨-, hTne, hTcl⟩ := Finset.mem_filter.mp hT
  have hreach : ∀ y ∈ T, ∀ x ∈ T, Relation.ReflTransGen R x y := by
    intro y hy x hx
    let S := T.filter fun x => Relation.ReflTransGen R x y
    have hPS : P S := ⟨⟨y, Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl⟩⟩,
      fun a b hab hb => by
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨hTcl a b hab hb.1, Relation.ReflTransGen.head hab hb.2⟩⟩
    have hle := hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPS⟩)
    have hST : S = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle
    have : x ∈ S := hST ▸ hx
    exact (Finset.mem_filter.mp this).2
  have hpred : ∀ y, ∃ x, 0 < B x y := by
    intro y
    by_contra h
    push Not at h
    have h0 : ∑ x, u x * (B x y : ℝ) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Nat.le_zero.mp (h x)]
    have := heig y
    nlinarith [hu y]
  let BT : Matrix T T ℕ := fun a b => B a b
  have : Nonempty T := ⟨⟨_, hTne.choose_spec⟩⟩
  have lift : ∀ x y, Relation.ReflTransGen R x y → ∀ hy : y ∈ T,
      ∃ hx : x ∈ T, Relation.ReflTransGen (fun a b : T => 0 < BT a b) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hy => ⟨hy, Relation.ReflTransGen.refl⟩
    | head hxz _ ih =>
      intro hy
      obtain ⟨hz, hz'⟩ := ih hy
      exact ⟨hTcl _ _ hxz hz, Relation.ReflTransGen.head hxz hz'⟩
  have hBT : (BT.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
    rw [isIrreducible_nat_iff_transGen]
    intro a b
    obtain ⟨x0, hx0⟩ := hpred b
    have hx0T : x0 ∈ T := hTcl _ _ hx0 b.2
    obtain ⟨_, h1⟩ := lift _ _ (hreach x0 hx0T a a.2) hx0T
    exact Relation.TransGen.tail' h1 hx0
  have heigT : ∀ b : T, ∑ a : T, u a * BT a b = μ * u b := by
    intro b
    rw [← heig b, Finset.sum_coe_sort T (fun x => u x * (B x b : ℝ))]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have : B x b = 0 := by
      by_contra h0
      exact hx (hTcl _ _ (Nat.pos_of_ne_zero h0) b.2)
    simp [this]
  have hperron : perronRoot BT hBT = μ :=
    perronRoot_eq_of_left_eigen BT hBT (fun a => u a) μ (fun a => (hu a).le)
      (fun h => (hu _).ne' (congrFun h (Classical.arbitrary T))) heigT
  by_cases hTu : T = Finset.univ
  · left
    rw [isIrreducible_nat_iff_transGen]
    intro x y
    have hx : x ∈ T := hTu ▸ Finset.mem_univ x
    have hy : y ∈ T := hTu ▸ Finset.mem_univ y
    have h := (isIrreducible_nat_iff_transGen BT).mp hBT ⟨x, hx⟩ ⟨y, hy⟩
    exact Relation.TransGen.lift (p := fun a b => 0 < B a b) Subtype.val (fun a b hab => hab) _ _ h
  · right
    have hcard : T.card < Fintype.card κ := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hTu)
    have hHS := Ham_Song BT hBT
    have hsum := card_succ_le_entrySum BT hBT (by rw [hperron]; exact hμ)
    rw [hperron, Fintype.card_coe] at hHS
    rw [Fintype.card_coe] at hsum
    have hsum' : ((T.card : ℕ) : ℝ) + 1 ≤ (matrixEntrySum BT : ℝ) := by exact_mod_cast hsum
    calc (2 : ℝ) ≤ μ ^ T.card := by linarith
      _ ≤ μ ^ (Fintype.card κ - 1) := pow_le_pow_right₀ hμ.le (by omega)

end Dichotomy

section TwoByTwo

/-- In an irreducible `2 × 2` matrix both off-diagonal entries are positive. -/
lemma offDiag_pos {B : Matrix (Fin 2) (Fin 2) ℕ} (hB : (B.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (i j : Fin 2) (hij : i ≠ j) : 0 < B i j := by
  by_contra h0
  have h0' : B i j = 0 := by omega
  have step : ∀ c, 0 < B i c → c = i := by
    intro c hc
    by_contra hci
    have hcj : c = j := by
      have := c.isLt; have := i.isLt; have := j.isLt
      rw [Ne, Fin.ext_iff] at hij; rw [Fin.ext_iff] at hci ⊢; omega
    rw [hcj] at hc; omega
  have key : ∀ b, Relation.TransGen (fun a b => 0 < B a b) i b → b = i := by
    intro b h
    induction h with
    | single hab => exact step _ hab
    | tail _ hcb ih => rw [ih] at hcb; exact step _ hcb
  exact hij (key j ((isIrreducible_nat_iff_transGen B).mp hB i j)).symm

/-- **Rank two.** A valid `2 × 2` rose matrix has Perron root at least the golden ratio, in the
form `ρ + 1 ≤ ρ ^ 2`. -/
lemma two_by_two {B : Matrix (Fin 2) (Fin 2) ℕ} (hB : (B.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h1 : 1 < perronRoot B hB)
    (hA : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, IsUnit A.det ∧
      ∀ i j, |A i j| ≤ (B i j : ℤ) ∧ Even ((B i j : ℤ) - |A i j|)) :
    perronRoot B hB + 1 ≤ perronRoot B hB ^ 2 := by
  set ρ := perronRoot B hB with hρ
  have hHS := Ham_Song B hB
  have hsum := card_succ_le_entrySum B hB h1
  simp only [Fintype.card_fin] at hHS hsum
  rw [← hρ] at hHS
  norm_num at hHS
  have h01 := offDiag_pos hB 0 1 (by decide)
  have h10 := offDiag_pos hB 1 0 (by decide)
  have hES : matrixEntrySum B = B 0 0 + B 0 1 + B 1 0 + B 1 1 := by
    simp [matrixEntrySum, Fin.sum_univ_two]; ring
  rcases Nat.lt_or_ge 3 (matrixEntrySum B) with hbig | hsmall
  · have : (4 : ℝ) ≤ matrixEntrySum B := by exact_mod_cast hbig
    nlinarith
  obtain ⟨A, hdet, hAB⟩ := hA
  -- the determinant is odd
  have hodd : ¬ Even A.det := by
    rcases Int.isUnit_iff.mp hdet with h | h <;> rw [h] <;> decide
  rw [Matrix.det_fin_two] at hodd
  have hpar : ∀ i j, Even (A i j) ↔ Even (B i j : ℤ) := by
    intro i j
    have := (hAB i j).2
    rw [Int.even_sub, even_abs] at this
    exact this.symm
  have habs0 : ∀ i j, B i j = 0 → A i j = 0 := by
    intro i j h
    have := (hAB i j).1
    rw [h] at this
    exact abs_nonpos_iff.mp (by exact_mod_cast this)
  obtain ⟨v, -, -, hv, -, hBv, -⟩ := perronRoot_spec B hB
  have hrow : ∀ i, (B i 0 : ℝ) * v 0 + B i 1 * v 1 = ρ * v i := by
    intro i
    have := congrFun hBv i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hv0 := hv 0
  have hv1 := hv 1
  -- case analysis on the entries
  have hcases : (B 0 0 = 1 ∧ B 1 1 = 0 ∧ B 0 1 = 1 ∧ B 1 0 = 1) ∨
      (B 0 0 = 0 ∧ B 1 1 = 1 ∧ B 0 1 = 1 ∧ B 1 0 = 1) ∨
      (B 0 0 = 0 ∧ B 1 1 = 0) := by omega
  rcases hcases with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b⟩
  · rw [a, c] at hr0; rw [b, d] at hr1
    push_cast at hr0 hr1
    -- ρ v0 = v0 + v1, ρ v1 = v0
    have : ρ ^ 2 * v 1 = (ρ + 1) * v 1 := by nlinarith
    have := mul_right_cancel₀ hv1.ne' this
    linarith
  · rw [a, c] at hr0; rw [b, d] at hr1
    push_cast at hr0 hr1
    have : ρ ^ 2 * v 0 = (ρ + 1) * v 0 := by nlinarith
    have := mul_right_cancel₀ hv0.ne' this
    linarith
  · -- `B 0 1 = 2` or `B 1 0 = 2`: the determinant is even
    exfalso
    apply hodd
    rw [habs0 0 0 a, habs0 1 1 b, zero_mul, zero_sub, even_neg]
    have : B 0 1 = 2 ∨ B 1 0 = 2 := by omega
    rcases this with h | h
    · exact Even.mul_right ((hpar 0 1).mpr (by rw [h]; decide)) _
    · exact Even.mul_left ((hpar 1 0).mpr (by rw [h]; decide)) _

end TwoByTwo

section Collapse

variable {n : ℕ}

lemma mem_cycles_iff (c : (bouquet n).E → ℤ) :
    c ∈ (bouquet n).cycles ↔ c (Sum.inr 0) + c (Sum.inr 1) = 0 := by
  constructor
  · intro h
    have := congrFun h true
    simpa [Graph.boundary, Fintype.sum_sum_type, Fin.sum_univ_two] using this
  · intro h
    funext v
    cases v <;> simp [Graph.boundary, Fintype.sum_sum_type, Fin.sum_univ_two] <;> linarith

/-- The edges of the collapsed rose: `castSucc i ↦` the loop `inl i`, `last ↦` the stem `inr 0`
(which becomes the loop `inr 0 · (inr 1)⁻¹` once `inr 1` is collapsed). -/
def ι (n : ℕ) (x : Fin (n + 1)) : (bouquet n).E :=
  Fin.lastCases (motive := fun _ => (bouquet n).E) (Sum.inr 0) Sum.inl x

@[simp] lemma ι_castSucc (i : Fin n) : ι n i.castSucc = Sum.inl i := by simp [ι]
@[simp] lemma ι_last : ι n (Fin.last n) = Sum.inr 0 := by simp [ι]

/-- **Valence-two collapse.** Collapsing the stem `inr 1` turns the bouquet into the rose of rank
`n + 1`; the row of `inr 1` is added to the row of `inr 0` and the column of `inr 1` is dropped
(Bestvina–Handel, Lemma 1.13). -/
def collapse (M : Matrix (bouquet n).E (bouquet n).E ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ :=
  fun x y => M (ι n x) (ι n y) + if x = Fin.last n then M (Sum.inr 1) (ι n y) else 0

/-- The left Perron eigenvector gives both stems the same weight. -/
lemma stem_weights_eq {M : Matrix (bouquet n).E (bouquet n).E ℕ}
    (hM : IsValidBouquetTransition n M) {w : (bouquet n).E → ℝ} (hw : ∀ i, 0 < w i)
    (hcol : ∀ j, ∑ i, w i * M i j = perronRoot M hM.irreducible * w j) :
    w (Sum.inr 0) = w (Sum.inr 1) := by
  set ρ := perronRoot M hM.irreducible
  have hpow : ∀ k j, ∑ i, w i * ((M ^ k) i j : ℝ) = ρ ^ k * w j := by
    intro k
    induction k with
    | zero => intro j; simp [Matrix.one_apply]
    | succ k ih =>
      intro j
      simp only [pow_succ, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ih, mul_assoc, ← Finset.mul_sum, hcol]
  set W := ∑ i, w i
  have hbound : ∀ k, ρ ^ k * |w (Sum.inr 0) - w (Sum.inr 1)| ≤ 2 * W := by
    intro k
    have hρk : 0 ≤ ρ ^ k := pow_nonneg (by linarith [hM.expanding]) k
    rw [← abs_of_nonneg hρk, ← abs_mul, mul_sub, ← hpow, ← hpow, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (hw i), mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (hw i).le
    obtain ⟨h1, h2⟩ := hM.balanced k i
    have h1' : ((M ^ k) i (Sum.inr 0) : ℝ) ≤ (M ^ k) i (Sum.inr 1) + 2 := by exact_mod_cast h1
    have h2' : ((M ^ k) i (Sum.inr 1) : ℝ) ≤ (M ^ k) i (Sum.inr 0) + 2 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  by_contra hne
  have hδ : 0 < |w (Sum.inr 0) - w (Sum.inr 1)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * W / |w (Sum.inr 0) - w (Sum.inr 1)|)
    hM.expanding
  rw [div_lt_iff₀ hδ] at hk
  linarith [hbound k]

/-- The collapsed matrix keeps the left Perron eigenvector (restricted along `ι`). -/
lemma collapse_left_eigen {M : Matrix (bouquet n).E (bouquet n).E ℕ} {w : (bouquet n).E → ℝ}
    (hw01 : w (Sum.inr 0) = w (Sum.inr 1)) {ρ : ℝ}
    (hcol : ∀ j, ∑ i, w i * M i j = ρ * w j) (y : Fin (n + 1)) :
    ∑ x, w (ι n x) * (collapse M x y : ℝ) = ρ * w (ι n y) := by
  rw [← hcol (ι n y), Fin.sum_univ_castSucc]
  simp only [collapse, ι_castSucc, ι_last, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.castSucc_ne_last, ite_false, ite_true, add_zero, Nat.cast_add]
  rw [hw01]; ring

/-- The induced map on the cycle space of the bouquet, in the basis `inl i`, `inr 0 - inr 1`, is
an integer matrix bounded by the collapsed transition matrix, with unit determinant. -/
lemma collapse_abelianization {M : Matrix (bouquet n).E (bouquet n).E ℕ}
    (hA : ∃ A : Matrix (bouquet n).E (bouquet n).E ℤ,
      Set.BijOn (fun c => Matrix.vecMul c A) (bouquet n).cycles (bouquet n).cycles ∧
      ∀ i j, |A i j| ≤ (M i j : ℤ) ∧ Even ((M i j : ℤ) - |A i j|)) :
    ∃ A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit A'.det ∧
      ∀ i j, |A' i j| ≤ (collapse M i j : ℤ) ∧ Even ((collapse M i j : ℤ) - |A' i j|) := by
  obtain ⟨A, hbij, hAM⟩ := hA
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun x y =>
    A (ι n x) (ι n y) - if x = Fin.last n then A (Sum.inr 1) (ι n y) else 0
  refine ⟨A', ?_, fun x y => ?_⟩
  · -- surjectivity of `c ↦ c A'`
    have hsurj : Function.Surjective (fun c : Fin (n + 1) → ℤ => c ᵥ* A') := by
      intro t
      let w : (bouquet n).E → ℤ :=
        Sum.elim (fun i => t i.castSucc) (fun j => if j = 0 then t (Fin.last n) else -t (Fin.last n))
      have hw : w ∈ (bouquet n).cycles := by
        rw [mem_cycles_iff]; simp [w]
      obtain ⟨c, hc, hcw⟩ := hbij.surjOn hw
      have hc01 := (mem_cycles_iff c).mp hc
      refine ⟨fun x => c (ι n x), funext fun y => ?_⟩
      have hy : (c ᵥ* A) (ι n y) = w (ι n y) := congrFun hcw (ι n y)
      have hwy : w (ι n y) = t y := by
        induction y using Fin.lastCases with
        | last => simp [w]
        | cast i => simp [w]
      rw [← hwy, ← hy]
      simp only [vecMul, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp only [A', ι_castSucc, ι_last,
        Fintype.sum_sum_type, Fin.sum_univ_two, Fin.castSucc_ne_last, ite_false, ite_true, sub_zero]
      have : c (Sum.inr 1) = -c (Sum.inr 0) := by linarith
      rw [this]; ring
    exact (Matrix.isUnit_iff_isUnit_det A').mp (Matrix.vecMul_surjective_iff_isUnit.mp hsurj)
  · simp only [collapse, A', Nat.cast_add]
    by_cases hx : x = Fin.last n
    · simp only [hx, ite_true, ι_last]
      obtain ⟨h1, h2⟩ := hAM (Sum.inr 0) (ι n y)
      obtain ⟨h3, h4⟩ := hAM (Sum.inr 1) (ι n y)
      refine ⟨(abs_sub _ _).trans (by linarith), ?_⟩
      rw [Int.even_sub, even_abs] at h2 h4 ⊢
      rw [Int.even_add, Int.even_sub]
      tauto
    · simp only [hx, ite_false, sub_zero]
      exact hAM _ _

end Collapse

/-! ## The lower bound -/

/-- No valid matrix on the `n`-bouquet has Perron root below the minimum. -/
theorem bouquet_minimal_perron_root {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (bouquet n).E (bouquet n).E ℕ} (hM : IsValidBouquetTransition n M) :
    bouquetStretch n ≤ perronRoot M hM.irreducible := by
  set ρ := perronRoot M hM.irreducible with hρ
  have h1 : 1 < ρ := hM.expanding
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec M hM.irreducible
  have hcol : ∀ j, ∑ i, w i * M i j = ρ * w j := fun j => by
    have := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hw01 := stem_weights_eq hM hw hcol
  have heig := collapse_left_eigen hw01 hcol
  rcases irreducible_or_two_le_pow (collapse M) (fun x => w (ι n x)) (fun x => hw _) ρ h1 heig
    with hirr | h2
  · have hρ' : perronRoot (collapse M) hirr = ρ :=
      perronRoot_eq_of_left_eigen _ hirr (fun x => w (ι n x)) ρ (fun x => (hw _).le)
        (fun h => (hw _).ne' (congrFun h 0)) heig
    have h1' : 1 < perronRoot (collapse M) hirr := by rw [hρ']; exact h1
    obtain ⟨A', hdet, hA'⟩ := collapse_abelianization hM.abelianization
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · obtain rfl : n = 1 := by omega
      have := two_by_two hirr h1' ⟨A', hdet, hA'⟩
      rw [hρ'] at this
      exact bouquetStretch_le le_rfl h1.le (by simpa using this)
    · have hvalid : RoseTheorem.IsValidRoseTransition (n + 1) (collapse M) :=
        ⟨hirr, h1', A', hdet, hA'⟩
      have := RoseTheorem.rose_minimal_perron_root (by omega) hvalid
      rwa [hρ', ← bouquetStretch_eq_rosePerronRoot hn2] at this
  · rw [Fintype.card_fin, Nat.add_sub_cancel] at h2
    refine bouquetStretch_le hn h1.le ?_
    rw [pow_succ]; nlinarith

/-! ## Train track maps have valid transition matrices -/

/-- Transition matrices of irreducible expanding train track maps are valid. -/
theorem bouquet_isValid_of_irreducibleTrainTrack {n : ℕ} (f : GraphMap (bouquet n))
    (hf : f.IsIrreducibleTrainTrack) : IsValidBouquetTransition n f.transitionMatrix where
  irreducible := hf.irreducible
  expanding := hf.expanding
  abelianization := ⟨f.signedMatrix, f.cycles_bijOn hf.homotopyEquiv,
    fun e e' => (bouquet n).signedVec_bound (f.emap e) e'⟩
  loop_even i := by
    have := stem_parity_of_isPath (f.isPath (Sum.inl i))
    have h : f.vmap ((bouquet n).src (Sum.inl i)) = f.vmap ((bouquet n).tgt (Sum.inl i)) := rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at this
    exact Nat.even_iff.mpr this
  stem_parity := by
    have h0 := stem_parity_of_isPath (f.isPath (Sum.inr 0))
    have h1 := stem_parity_of_isPath (f.isPath (Sum.inr 1))
    exact h0.trans h1.symm
  balanced k i := by
    rw [transitionMatrix_pow_apply, transitionMatrix_pow_apply]
    have := abs_stemDiff_le_two (isPath_iterate f k i) (hf.trainTrack k i)
    rw [stemDiff, abs_le] at this
    omega

/-! ## The optimal map -/

section Optimal

variable {n : ℕ}

/-- The image of the loop `inl i` under the optimal map: the next loop, or `inr 0 · (inr 1)⁻¹`
for the last loop. -/
def loopImage (n : ℕ) (i : Fin n) : List (bouquet n).Letter :=
  if h : i.val + 1 < n then [(Sum.inl ⟨i.val + 1, h⟩, true)]
  else [(Sum.inr 0, true), (Sum.inr 1, false)]

lemma isPath_loopImage (i : Fin n) : (bouquet n).IsPath false false (loopImage n i) := by
  unfold loopImage; split_ifs <;> simp [Graph.start, Graph.finish]

lemma isReduced_loopImage (i : Fin n) : FreeGroup.IsReduced (loopImage n i) := by
  unfold loopImage; split_ifs <;> simp [FreeGroup.IsReduced]

lemma loopImage_ne_nil (i : Fin n) : loopImage n i ≠ [] := by
  unfold loopImage; split_ifs <;> simp

/-- **The optimal map.** Both vertices go to `0`; `Lᵢ ↦ Lᵢ₊₁` for `i < n - 1`,
`Lₙ₋₁ ↦ S₀ S̄₁`, `S₀ ↦ L₀` and `S₁ ↦ f(L₀)`, where `Lᵢ = inl i` and `Sⱼ = inr j`. On the rose of
rank `n + 1` (with `z = S₀ S̄₁`) this is `Lᵢ ↦ Lᵢ₊₁`, `Lₙ₋₁ ↦ z`, `z ↦ L₀ f(L₀)⁻¹`. -/
def optMap (n : ℕ) (hn : 1 ≤ n) : GraphMap (bouquet n) where
  vmap _ := false
  emap := Sum.elim (loopImage n)
    (fun j => if j = 0 then [(Sum.inl ⟨0, hn⟩, true)] else loopImage n ⟨0, hn⟩)
  isPath e := by
    rcases e with i | j
    · exact isPath_loopImage i
    · show (bouquet n).IsPath false false _
      fin_cases j
      · simp [Graph.start, Graph.finish]
      · exact isPath_loopImage _
  ne_nil e := by
    rcases e with i | j
    · exact loopImage_ne_nil i
    · fin_cases j
      · simp
      · exact loopImage_ne_nil _
  isReduced e := by
    rcases e with i | j
    · exact isReduced_loopImage i
    · fin_cases j
      · simp [FreeGroup.IsReduced]
      · exact isReduced_loopImage _


/-- A homotopy inverse of the optimal map: `Lᵢ ↦ Lᵢ₋₁` for `i ≥ 1`, `L₀ ↦ S₀ S̄₁ L₀`,
`S₀ ↦ Lₙ₋₁ S₁`, `S₁ ↦ S₁`, vertices fixed. -/
def optInv (n : ℕ) (hn : 1 ≤ n) : PathMap (bouquet n) (bouquet n) where
  vmap v := v
  emap := Sum.elim
    (fun i => if h : i.val = 0 then [(Sum.inr 0, true), (Sum.inr 1, false), (Sum.inl ⟨0, hn⟩, true)]
      else [(Sum.inl ⟨i.val - 1, by omega⟩, true)])
    (fun j => if j = 0 then [(Sum.inl ⟨n - 1, by omega⟩, true), (Sum.inr 1, true)]
      else [(Sum.inr 1, true)])
  isPath e := by
    rcases e with i | j
    · show (bouquet n).IsPath false false _
      simp only [Sum.elim_inl]
      split_ifs <;> simp [Graph.start, Graph.finish]
    · show (bouquet n).IsPath false true _
      simp only [Sum.elim_inr]
      split_ifs <;> simp [Graph.start, Graph.finish]


variable (hn : 1 ≤ n)

@[simp] lemma optMap_inl (i : Fin n) : (optMap n hn).emap (Sum.inl i) = loopImage n i := rfl
@[simp] lemma optMap_inr0 : (optMap n hn).emap (Sum.inr 0) = [(Sum.inl ⟨0, hn⟩, true)] := rfl
@[simp] lemma optMap_inr1 : (optMap n hn).emap (Sum.inr 1) = loopImage n ⟨0, hn⟩ := rfl

/-- The direction map of the optimal map has no fixed point. -/
lemma optMap_Df_ne (a : (bouquet n).Letter) : (optMap n hn).Df a ≠ a := by
  rcases a with ⟨i | j, b⟩
  · cases b <;> simp only [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, optMap_inl,
      loopImage] <;> split_ifs <;> simp [FreeGroup.invRev] <;> intro h <;>
      have := congrArg Fin.val h <;> simp at this
  · fin_cases j <;> cases b <;> simp only [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap,
      Fin.zero_eta, Fin.mk_one, optMap_inr0, optMap_inr1, loopImage] <;> split_ifs <;>
      simp [FreeGroup.invRev]

lemma optMap_legal : (optMap n hn).Legal (Sum.inr 0, true) (Sum.inr 1, false) := by
  intro m
  cases m with
  | zero => simp
  | succ k =>
    have h0 : (optMap n hn).Df (Sum.inr 0, false) = (Sum.inl ⟨0, hn⟩, false) := by
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, FreeGroup.invRev]
    have h1 : (optMap n hn).Df (Sum.inr 1, false) = (optMap n hn).Df (Sum.inl ⟨0, hn⟩, false) := by
      simp only [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, optMap_inl, optMap_inr1]
      unfold loopImage
      split_ifs <;> simp [FreeGroup.invRev]
    simp only [Bool.not_true]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h0, h1,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact fun h => optMap_Df_ne hn _ h.symm

theorem optMap_isTrainTrack : (optMap n hn).IsTrainTrack := by
  refine GraphMap.isTrainTrack_of_legal fun e => ?_
  have hloop : ∀ i : Fin n, (loopImage n i).IsChain (optMap n hn).Legal := by
    intro i
    unfold loopImage
    split_ifs
    · exact List.isChain_singleton _
    · exact List.IsChain.cons_cons (optMap_legal hn) (List.isChain_singleton _)
  rcases e with i | j
  · exact hloop i
  · fin_cases j
    · exact List.isChain_singleton _
    · exact hloop _

lemma mk_cons_cons {α : Type*} (a b : α × Bool) (l : List (α × Bool)) :
    FreeGroup.mk (a :: b :: l) = FreeGroup.mk [a] * FreeGroup.mk (b :: l) := by
  rw [FreeGroup.mul_mk]; rfl

lemma optMap_freeHom (x : (bouquet n).E) :
    (optMap n hn).toPathMap.freeHom (FreeGroup.of x) = FreeGroup.mk ((optMap n hn).emap x) := by
  simp [PathMap.freeHom, GraphMap.toPathMap]

lemma optInv_freeHom (x : (bouquet n).E) :
    (optInv n hn).freeHom (FreeGroup.of x) = FreeGroup.mk ((optInv n hn).emap x) := by
  simp [PathMap.freeHom]

/-- `g ∘ f` is the identity on the loops, in the free group. -/
lemma optInv_loopImage (i : Fin n) :
    FreeGroup.mk ((optInv n hn).mapPath (loopImage n i)) = FreeGroup.of (Sum.inl i) := by
  rw [PathMap.mk_mapPath]
  unfold loopImage
  split_ifs with h
  · rw [FreeGroup.mk_eq_of, optInv_freeHom]
    simp only [optInv, Sum.elim_inl, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
    rw [FreeGroup.mk_eq_of]
    congr 2
  · rw [mk_cons_cons, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, map_mul, map_inv,
      optInv_freeHom, optInv_freeHom]
    simp only [optInv, Sum.elim_inr, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false, mk_cons_cons, FreeGroup.mk_eq_of]
    have : (⟨n - 1, by omega⟩ : Fin n) = i := by ext; simp; omega
    rw [this]; group

/-- `f ∘ g` is the identity on the loops, in the free group. -/
lemma optMap_optInv_loop (i : Fin n) :
    FreeGroup.mk ((optMap n hn).toPathMap.mapPath ((optInv n hn).emap (Sum.inl i))) =
      FreeGroup.of (Sum.inl i) := by
  rw [PathMap.mk_mapPath]
  simp only [optInv, Sum.elim_inl]
  split_ifs with h
  · rw [mk_cons_cons, mk_cons_cons, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of,
      FreeGroup.mk_eq_of, map_mul, map_mul, map_inv, optMap_freeHom, optMap_freeHom,
      optMap_freeHom]
    simp only [optMap_inr0, optMap_inr1, optMap_inl, FreeGroup.mk_eq_of]
    have : (⟨0, hn⟩ : Fin n) = i := by ext; simp [h]
    rw [this]; group
  · rw [FreeGroup.mk_eq_of, optMap_freeHom, optMap_inl]
    unfold loopImage
    rw [dite_eq_left (show i.val - 1 + 1 < n by omega)]
    rw [FreeGroup.mk_eq_of]
    congr 2; ext; simp; omega

theorem optMap_isHomotopyEquiv : (optMap n hn).IsHomotopyEquiv := by
  refine GraphMap.isHomotopyEquiv_of_toPathMap _ ⟨optInv n hn, ?_, ?_⟩
  · refine ⟨fun v => if v then [(Sum.inl ⟨0, hn⟩, false), (Sum.inr 1, true)] else [],
      fun v => ?_, fun e => ?_⟩
    · cases v <;> simp [optInv, optMap, PathMap.comp, PathMap.id, GraphMap.toPathMap,
        Graph.start, Graph.finish]
    · rcases e with i | j
      · change FreeGroup.mk ((optInv n hn).mapPath (loopImage n i)) * FreeGroup.mk [] =
          FreeGroup.mk [] * FreeGroup.mk [(Sum.inl i, true)]
        rw [optInv_loopImage, ← FreeGroup.one_eq_mk, FreeGroup.mk_eq_of]; group
      · fin_cases j
        · change FreeGroup.mk ((optInv n hn).mapPath [(Sum.inl ⟨0, hn⟩, true)]) *
              FreeGroup.mk [(Sum.inl ⟨0, hn⟩, false), (Sum.inr 1, true)] =
            FreeGroup.mk [] * FreeGroup.mk [(Sum.inr 0, true)]
          rw [PathMap.mk_mapPath, FreeGroup.mk_eq_of, optInv_freeHom, ← FreeGroup.one_eq_mk,
            FreeGroup.mk_eq_of]
          simp only [optInv, Sum.elim_inl, dite_true, mk_cons_cons, FreeGroup.mk_eq_of,
            FreeGroup.mk_eq_inv_of]
          group
        · change FreeGroup.mk ((optInv n hn).mapPath (loopImage n ⟨0, hn⟩)) *
              FreeGroup.mk [(Sum.inl ⟨0, hn⟩, false), (Sum.inr 1, true)] =
            FreeGroup.mk [] * FreeGroup.mk [(Sum.inr 1, true)]
          rw [optInv_loopImage]
          simp only [← FreeGroup.one_eq_mk, mk_cons_cons, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]
          group
  · refine ⟨fun v => if v then FreeGroup.invRev (loopImage n ⟨0, hn⟩) ++ [(Sum.inr 1, true)]
      else [], fun v => ?_, fun e => ?_⟩
    · cases v
      · rfl
      · show (bouquet n).IsPath false true
          (FreeGroup.invRev (loopImage n ⟨0, hn⟩) ++ [(Sum.inr 1, true)])
        exact Graph.isPath_append.mpr ⟨false, Graph.isPath_invRev (isPath_loopImage _),
          (by simp [Graph.start, Graph.finish] : (bouquet n).IsPath false true [(Sum.inr 1, true)])⟩
    · rcases e with i | j
      · change FreeGroup.mk ((optMap n hn).toPathMap.mapPath ((optInv n hn).emap (Sum.inl i))) *
            FreeGroup.mk [] = FreeGroup.mk [] * FreeGroup.mk [(Sum.inl i, true)]
        rw [optMap_optInv_loop, ← FreeGroup.one_eq_mk, FreeGroup.mk_eq_of]; group
      · fin_cases j
        · change FreeGroup.mk ((optMap n hn).toPathMap.mapPath
              [(Sum.inl ⟨n - 1, by omega⟩, true), (Sum.inr 1, true)]) *
              FreeGroup.mk (FreeGroup.invRev (loopImage n ⟨0, hn⟩) ++ [(Sum.inr 1, true)]) =
            FreeGroup.mk [] * FreeGroup.mk [(Sum.inr 0, true)]
          rw [PathMap.mk_mapPath, mk_cons_cons, FreeGroup.mk_eq_of, FreeGroup.mk_eq_of, map_mul,
            optMap_freeHom, optMap_freeHom, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
            ← FreeGroup.one_eq_mk, FreeGroup.mk_eq_of, FreeGroup.mk_eq_of, optMap_inl, optMap_inr1]
          have hlast : loopImage n ⟨n - 1, by omega⟩ = [(Sum.inr 0, true), (Sum.inr 1, false)] := by
            unfold loopImage; rw [dite_eq_right (by simp; omega)]
          rw [hlast, mk_cons_cons, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of]
          group
        · change FreeGroup.mk ((optMap n hn).toPathMap.mapPath [(Sum.inr 1, true)]) *
              FreeGroup.mk (FreeGroup.invRev (loopImage n ⟨0, hn⟩) ++ [(Sum.inr 1, true)]) =
            FreeGroup.mk [] * FreeGroup.mk [(Sum.inr 1, true)]
          rw [PathMap.mk_mapPath, FreeGroup.mk_eq_of, optMap_freeHom, ← FreeGroup.mul_mk,
            ← FreeGroup.inv_mk, ← FreeGroup.one_eq_mk, FreeGroup.mk_eq_of, optMap_inr1]
          group

lemma optMap_pos {x y : (bouquet n).E} {b : Bool} (h : (y, b) ∈ (optMap n hn).emap x) :
    0 < (optMap n hn).transitionMatrix x y :=
  List.countP_pos_iff.mpr ⟨_, h, by simp⟩

theorem optMap_irreducible :
    ((optMap n hn).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen]
  set R := fun a b => 0 < (optMap n hn).transitionMatrix a b
  have hlast : n - 1 < n := by omega
  have arcL : ∀ (i : Fin n) (h : i.val + 1 < n), R (Sum.inl i) (Sum.inl ⟨i.val + 1, h⟩) :=
    fun i h => optMap_pos hn (b := true) (by simp [loopImage, h])
  have hLn : loopImage n ⟨n - 1, hlast⟩ = [(Sum.inr 0, true), (Sum.inr 1, false)] := by
    unfold loopImage; rw [dite_eq_right (by simp; omega)]
  have arc0 : R (Sum.inl ⟨n - 1, hlast⟩) (Sum.inr 0) :=
    optMap_pos hn (b := true) (by rw [optMap_inl, hLn]; simp)
  have arc1 : R (Sum.inl ⟨n - 1, hlast⟩) (Sum.inr 1) :=
    optMap_pos hn (b := false) (by rw [optMap_inl, hLn]; simp)
  have arcS : R (Sum.inr 0) (Sum.inl ⟨0, hn⟩) := optMap_pos hn (b := true) (by simp)
  have toLast : ∀ k (i : Fin n), n - 1 - i.val = k →
      Relation.ReflTransGen R (Sum.inl i) (Sum.inl ⟨n - 1, hlast⟩) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = ⟨n - 1, hlast⟩ := by ext; simp; omega
      rw [this]
    | succ k ih =>
      intro i hi
      exact Relation.ReflTransGen.head (arcL i (by omega)) (ih _ (by simp; omega))
  have fromFirst : ∀ m (h : m < n), Relation.ReflTransGen R (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨m, h⟩) := by
    intro m
    induction m with
    | zero => intro h; rfl
    | succ m ih => intro h; exact (ih (by omega)).tail (arcL ⟨m, by omega⟩ h)
  have toS0 : ∀ x, Relation.ReflTransGen R x (Sum.inr 0) := by
    rintro (i | j)
    · exact (toLast _ i rfl).tail arc0
    · fin_cases j
      · rfl
      · by_cases h1 : 1 < n
        · have : R (Sum.inr 1) (Sum.inl ⟨1, h1⟩) :=
            optMap_pos hn (b := true) (by simp [loopImage, h1])
          exact Relation.ReflTransGen.head this ((toLast _ _ rfl).tail arc0)
        · have : R (Sum.inr 1) (Sum.inr 0) :=
            optMap_pos hn (b := true) (by simp [loopImage, h1])
          exact Relation.ReflTransGen.single this
  have fromL0 : ∀ z, Relation.ReflTransGen R (Sum.inl ⟨0, hn⟩) z := by
    rintro (i | j)
    · exact fromFirst i.val i.isLt
    · fin_cases j
      · exact (fromFirst _ hlast).tail arc0
      · exact (fromFirst _ hlast).tail arc1
  intro x z
  exact (Relation.TransGen.tail' (toS0 x) arcS).trans_left (fromL0 z)

lemma sum_countP_mul {E : Type*} [Fintype E] [DecidableEq E] (l : List (E × Bool)) (v : E → ℝ) :
    ∑ y, (l.countP (fun a => a.1 = y) : ℝ) * v y = (l.map fun a => v a.1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ih, List.map_cons, List.sum_cons]
    ring

/-- The optimal map has stretch factor `bouquetStretch n`. -/
theorem optMap_perronRoot :
    perronRoot (optMap n hn).transitionMatrix (optMap_irreducible hn) = bouquetStretch n := by
  obtain ⟨hr1, hr⟩ := bouquetStretch_spec hn
  set r := bouquetStretch n
  have hr0 : 0 < r := by linarith
  let v : (bouquet n).E → ℝ := Sum.elim (fun i => r ^ i.val) (fun j => if j = 0 then r⁻¹ else 1)
  have hloop : ∀ i : Fin n, ((loopImage n i).map fun a => v a.1).sum = r * r ^ i.val := by
    intro i
    unfold loopImage
    split_ifs with h
    · simp [v, pow_succ]; ring
    · have hi : i.val + 1 = n := by omega
      simp only [v, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sum.elim_inr,
        ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, add_zero]
      rw [← pow_succ', hi]
      have : r ^ n * r = r + 1 := by rw [← pow_succ]; exact hr
      field_simp
      linarith
  refine (perronRoot_unique _ _ v r (fun x => ?_) (fun h => ?_) (funext fun x => ?_)).symm
  · rcases x with i | j
    · exact (pow_pos hr0 _).le
    · simp only [v, Sum.elim_inr]; split_ifs <;> positivity
  · have := congrFun h (Sum.inr 1); simp [v] at this
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ y, ((optMap n hn).transitionMatrix x y : ℝ) * v y = r * v x
    simp only [GraphMap.transitionMatrix, sum_countP_mul]
    rcases x with i | j
    · rw [optMap_inl, hloop]; rfl
    · fin_cases j
      · simp [v]; field_simp
      · simp only [Fin.mk_one, optMap_inr1, hloop]; simp [v]

end Optimal

/-! ## The Bouquet theorem -/

/-- **The Bouquet theorem (problem statement).** For `1 ≤ n`, some irreducible train track map of
the `n`-bouquet has stretch factor `bouquetStretch n` (the positive root of `x^(n+1) - x - 1`), and
no irreducible train track map of the `n`-bouquet has a smaller one. -/
theorem bouquet_min_stretchFactor {n : ℕ} (hn : 1 ≤ n) :
    (∃ (f : GraphMap (bouquet n)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = bouquetStretch n) ∧
      ∀ (g : GraphMap (bouquet n)) (hg : g.IsIrreducibleTrainTrack),
        bouquetStretch n ≤ g.stretchFactor hg := by
  refine ⟨⟨optMap n hn, ⟨optMap_isHomotopyEquiv hn, optMap_isTrainTrack hn,
    optMap_irreducible hn, ?_⟩, optMap_perronRoot hn⟩,
    fun g hg => bouquet_minimal_perron_root hn (bouquet_isValid_of_irreducibleTrainTrack g hg)⟩
  rw [optMap_perronRoot hn]
  exact (bouquetStretch_spec hn).1

/-! ## Forbidden characteristic polynomials

The Perron root is a root of the characteristic polynomial, so the lower bound rules out every
characteristic polynomial `x^(n+2) - q(x)` with `q(x) < x² + x` for `x > 1`. In particular the four
polynomials below `x^(n+2) - x² - x = x (x^(n+1) - x - 1)` in the Perron-root order
(`x^(n+2) - 2`, `x^(n+2) - x - 1`, `x^(n+2) - 2x`, `x^(n+2) - x² - 1`) never occur. -/

section Forbidden

open Polynomial

variable {n : ℕ}

/-- The Perron root of a nonnegative integer matrix is a root of its characteristic polynomial. -/
lemma charpoly_eval_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℕ) (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ((M.map (Nat.cast : ℕ → ℤ)).charpoly.map (Int.castRingHom ℝ)).eval
      (perronRoot M hM) = 0 := by
  obtain ⟨v, -, -, hv, -, hMv, -⟩ := perronRoot_spec M hM
  rw [← charpoly_map, Matrix.map_map]
  have hcast : ((Int.castRingHom ℝ) ∘ (Nat.cast : ℕ → ℤ)) = (Nat.cast : ℕ → ℝ) := by
    funext x; simp
  rw [hcast, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine ⟨v, fun h => (hv (Classical.arbitrary ι)).ne' (by simp [h]), ?_⟩
  rw [sub_mulVec, hMv, scalar_apply, sub_eq_zero]
  funext i; simp [mulVec_diagonal]

/-- **Forbidden characteristic polynomials.** If `q(x) < x² + x` for every `x > 1`, then no
valid transition matrix of the `n`-bouquet has characteristic polynomial `x^(n+2) - q(x)`: its
Perron root would be a root `ρ > 1` of `x^(n+2) = q(x)`, but `ρ ≥ bouquetStretch n` forces
`ρ^(n+2) ≥ ρ² + ρ > q(ρ)`. -/
theorem charpoly_ne_of_lt (hn : 1 ≤ n) {M : Matrix (bouquet n).E (bouquet n).E ℕ}
    (hM : IsValidBouquetTransition n M) (q : ℤ[X])
    (hq : ∀ x : ℝ, 1 < x → (q.map (Int.castRingHom ℝ)).eval x < x ^ 2 + x) :
    (M.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - q := by
  intro h
  set ρ := perronRoot M hM.irreducible
  have h1 : 1 < ρ := hM.expanding
  have hroot := charpoly_eval_perronRoot M hM.irreducible
  rw [h] at hroot
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_pow,
    eval_X] at hroot
  have hge : bouquetStretch n ≤ ρ := bouquet_minimal_perron_root hn hM
  obtain ⟨hs1, hs⟩ := bouquetStretch_spec hn
  have hρ : ρ + 1 ≤ ρ ^ (n + 1) := by
    rcases hge.lt_or_eq with hlt | heq
    · have := rosePoly_lt hn hs1.le hlt
      unfold rosePoly at this; linarith
    · rw [← heq]; linarith
  have := hq ρ h1
  have hpow : ρ ^ (n + 2) = ρ * ρ ^ (n + 1) := by ring
  nlinarith

/-- No valid transition matrix of the `n`-bouquet (`n + 2` edges) has characteristic polynomial
`x^(n+2) - 2`, `x^(n+2) - x - 1`, `x^(n+2) - 2x` or `x^(n+2) - x² - 1`. -/
theorem charpoly_ne_four (hn : 1 ≤ n) {M : Matrix (bouquet n).E (bouquet n).E ℕ}
    (hM : IsValidBouquetTransition n M) :
    (M.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - 2 ∧
      (M.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - X - 1 ∧
      (M.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - 2 * X ∧
      (M.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - X ^ 2 - 1 := by
  refine ⟨charpoly_ne_of_lt hn hM 2 fun x hx => ?_, ?_, ?_, ?_⟩
  · simp; nlinarith
  · rw [sub_sub]; exact charpoly_ne_of_lt hn hM _ fun x hx => by simp; nlinarith
  · exact charpoly_ne_of_lt hn hM _ fun x hx => by simp; nlinarith
  · rw [sub_sub]; exact charpoly_ne_of_lt hn hM _ fun x hx => by simp; nlinarith

/-- The same for train track maps: no irreducible expanding train track map of the `n`-bouquet has
transition matrix with characteristic polynomial `x^(n+2) - 2`, `x^(n+2) - x - 1`,
`x^(n+2) - 2x` or `x^(n+2) - x² - 1`. -/
theorem trainTrack_charpoly_ne_four (hn : 1 ≤ n) (f : GraphMap (bouquet n))
    (hf : f.IsIrreducibleTrainTrack) :
    (f.transitionMatrix.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - 2 ∧
      (f.transitionMatrix.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - X - 1 ∧
      (f.transitionMatrix.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - 2 * X ∧
      (f.transitionMatrix.map (Nat.cast : ℕ → ℤ)).charpoly ≠ X ^ (n + 2) - X ^ 2 - 1 :=
  charpoly_ne_four hn (bouquet_isValid_of_irreducibleTrainTrack f hf)

end Forbidden

end Bouquet
