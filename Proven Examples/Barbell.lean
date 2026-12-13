import BestvinaHandel.Potential
import «Proven Examples».Bouquet

open Matrix TrainTrack

/-!
# Barbells (Lean 4)

`barbellGraph n m` has vertices `false` (= 0) and `true` (= 1), `n` loops `A i` at `0`, `n` loops
`B i` at `1` and `m` edges `S j` from `0` to `1`. The two families studied here:

* `barbell1 n = barbellGraph n 1`: the website's `n(0-0) 0-1 n(1-1)`, rank `2n`;
* `barbell2 n = barbellGraph n 2`: the website's `n(0-0) 0-1 0-1 n(1-1)`, rank `2n + 1`.

This file constructs, for every `n`, an irreducible expanding train track map whose stretch factor
is the root `> 1` of

* `x^(2n+1) - x^(2n) - x² - 1` for `barbell1 n` (`n ≥ 2`),
* `x^(2n+1) - x^(2n) - 1` for `barbell2 n` (`n ≥ 1`).

The exhaustive search finds these values to be the minimum for `n ≤ 4` (README §18). The matching
lower bounds, for every `n`, are proved in `Barbell1.lean` (`Barbell.barbell1_min_stretchFactor`)
and `Barbell2.lean` (`Barbell.barbell2_min_stretchFactor`).

## Main statements

* `Barbell.barbell2_upper` (`1 ≤ n`): some irreducible train track map of `barbell2 n` has stretch
  factor `stretch2 n`, the positive root of `x^(2n+1) - x^(2n) - 1`
* `Barbell.barbell1_upper` (`2 ≤ n`): some irreducible train track map of `barbell1 n` has stretch
  factor `stretch1 n`, the positive root of `x^(2n+1) - x^(2n) - x² - 1`

## The maps

Both maps swap the two vertices and send the loops around a cycle `A₀ → B₀ → A₁ → ⋯`:

* `barbell2`: `A₀ ↦ S̄₀ S₁`, `Aᵢ ↦ Bᵢ` (`i ≥ 1`), `Bᵢ ↦ Aᵢ₊₁`, `Bₙ₋₁ ↦ A₀`, `S₀ ↦ S̄₁`, `S₁ ↦ B₀ S̄₀`;
* `barbell1`: `Aᵢ ↦ Bᵢ`, `Bᵢ ↦ Aᵢ₊₁`, `Bₙ₋₁ ↦ Ā₀ S B₀ S̄`, `S ↦ S̄ A₀`.

## Proof techniques

* homotopy equivalence: an explicit inverse on the free group on the edges
  (`GraphMap.isHomotopyEquiv_of_inverse`);
* train track: a *potential* on directions that `Df` shifts by an injective map
  (`GraphMap.isTrainTrack_of_potential`): a `Df`-invariant colouring for `barbell2`, a phase mod
  `2n + 2` that `Df` advances by one for `barbell1`;
* irreducibility: a Hamiltonian cycle in the transition graph;
* stretch factor: an explicit positive eigenvector (`perronRoot_unique`).
-/

namespace Barbell

/-- The barbell graph: loops `inl (inl i)` at `0`, loops `inl (inr i)` at `1`, and edges `inr j`
from `0` to `1`. -/
abbrev barbellGraph (n m : ℕ) : Graph where
  V := Bool
  E := (Fin n ⊕ Fin n) ⊕ Fin m
  src e := Sum.elim (fun l => l.isRight) (fun _ => false) e
  tgt e := Sum.elim (fun l => l.isRight) (fun _ => true) e

variable {n m : ℕ}

/-- The loop `A i` at `0`. -/
abbrev A (i : Fin n) : (barbellGraph n m).E := Sum.inl (Sum.inl i)
/-- The loop `B i` at `1`. -/
abbrev B (i : Fin n) : (barbellGraph n m).E := Sum.inl (Sum.inr i)
/-- The edge `S j` from `0` to `1`. -/
abbrev S (j : Fin m) : (barbellGraph n m).E := Sum.inr j

end Barbell

namespace Barbell

local notation "o" => FreeGroup.of

/-- A word as a product of generators and their inverses. -/
lemma mk_eq_prod {α : Type*} (l : List (α × Bool)) :
    FreeGroup.mk l = (l.map fun a => if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih, show a :: l = [a] ++ l from rfl, ← FreeGroup.mul_mk]
    rcases a with ⟨x, b⟩
    cases b
    · simp [FreeGroup.mk_eq_inv_of]
    · simp [FreeGroup.mk_eq_of]

lemma freeHom_of {G : Graph} (f : GraphMap G) (e : G.E) :
    f.freeHom (FreeGroup.of e) = FreeGroup.mk (f.emap e) := by
  simp [GraphMap.freeHom]

/-! ## The stretch factors -/

section Roots

/-- `x^(2n+1) - x^(2n) - x² - 1`, the polynomial of `barbell1 n`. -/
def poly1 (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n + 1) - x ^ (2 * n) - x ^ 2 - 1

/-- `x^(2n+1) - x^(2n) - 1`, the polynomial of `barbell2 n`. -/
def poly2 (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n + 1) - x ^ (2 * n) - 1

/-- The stretch factor of the optimal map of `barbell1 n`: the positive root of `poly1 n`. -/
noncomputable def stretch1 (n : ℕ) : ℝ := Bouquet.posRoot (poly1 n)

/-- The stretch factor of the optimal map of `barbell2 n`: the positive root of `poly2 n`. -/
noncomputable def stretch2 (n : ℕ) : ℝ := Bouquet.posRoot (poly2 n)

lemma posRoot_eq {p : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hp : p r = 0)
    (huniq : ∀ x, 0 < x → p x = 0 → x = r) : Bouquet.posRoot p = r := by
  have : {x : ℝ | 0 < x ∧ p x = 0} = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ => huniq x hx h, by rintro rfl; exact ⟨hr, hp⟩⟩
  rw [Bouquet.posRoot, this, csInf_singleton]

lemma exists_root_Icc {p : ℝ → ℝ} (hc : Continuous p) (h1 : p 1 < 0) (h2 : 0 ≤ p 2) :
    ∃ r, 1 < r ∧ p r = 0 := by
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p 1) (p 2) from ⟨h1.le, h2⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 fun h => ?_, hr0⟩
  rw [← h] at hr0; linarith

variable {n : ℕ}

lemma poly2_eq (x : ℝ) : poly2 n x = x ^ (2 * n) * (x - 1) - 1 := by
  unfold poly2; ring

lemma poly1_eq (x : ℝ) : poly1 n x = x ^ (2 * n) * (x - 1) - (x ^ 2 + 1) := by
  unfold poly1; ring

lemma one_lt_of_pow_mul {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : x ^ (2 * n) * (x - 1) = c) :
    1 < x := by
  by_contra hx1
  have : x ^ (2 * n) * (x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.le _) (by linarith)
  linarith

lemma stretch2_spec :
    1 < stretch2 n ∧ stretch2 n ^ (2 * n) * (stretch2 n - 1) = 1 := by
  obtain ⟨r, hr, hr0⟩ := exists_root_Icc (p := poly2 n) (by unfold poly2; fun_prop)
    (by simp [poly2]) (by
      rw [poly2_eq]; have : (1 : ℝ) ≤ 2 ^ (2 * n) := one_le_pow₀ (by norm_num)
      linarith)
  have huniq : ∀ x, 0 < x → poly2 n x = 0 → x = r := by
    intro x hx h
    rw [poly2_eq, sub_eq_zero] at h hr0
    have hx1 := one_lt_of_pow_mul hx one_pos h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := pow_le_pow_left₀ hx.le hlt.le (2 * n)
      have := pow_pos hx (2 * n)
      nlinarith
    · have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ r) hlt.le (2 * n)
      have := pow_pos (by linarith : (0 : ℝ) < r) (2 * n)
      nlinarith
  rw [stretch2, posRoot_eq (by linarith) hr0 huniq]
  rw [poly2_eq, sub_eq_zero] at hr0
  exact ⟨hr, hr0⟩

lemma stretch1_spec (hn : 2 ≤ n) :
    1 < stretch1 n ∧ stretch1 n ^ (2 * n) * (stretch1 n - 1) = stretch1 n ^ 2 + 1 := by
  obtain ⟨r, hr, hr0⟩ := exists_root_Icc (p := poly1 n) (by unfold poly1; fun_prop)
    (by norm_num [poly1]) (by
      rw [poly1_eq]
      have : (2 : ℝ) ^ 4 ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith)
  -- with `m = 2n - 2`, a root satisfies `(x^m (x - 1) - 1) x² = 1`
  have key : ∀ x : ℝ, 0 < x → poly1 n x = 0 →
      1 < x ∧ (x ^ (2 * n - 2) * (x - 1) - 1) * x ^ 2 = 1 := by
    intro x hx h
    rw [poly1_eq, sub_eq_zero] at h
    refine ⟨one_lt_of_pow_mul hx (by positivity) h, ?_⟩
    have : x ^ (2 * n) = x ^ (2 * n - 2) * x ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this] at h; linear_combination h
  have huniq : ∀ x, 0 < x → poly1 n x = 0 → x = r := by
    have mono : ∀ x y : ℝ, 0 < x → poly1 n x = 0 → poly1 n y = 0 → x < y → False := by
      intro x y hx hx0 hy0 hxy
      obtain ⟨hx1, hx'⟩ := key x hx hx0
      obtain ⟨hy1, hy'⟩ := key y (by linarith) hy0
      have h1 := pow_le_pow_left₀ hx.le hxy.le (2 * n - 2)
      have h2 := pow_pos hx (2 * n - 2)
      have ha : x ^ (2 * n - 2) * (x - 1) < y ^ (2 * n - 2) * (y - 1) := by nlinarith
      have ha1 : 0 < x ^ (2 * n - 2) * (x - 1) - 1 := by
        by_contra hneg; nlinarith [sq_nonneg x, not_lt.mp hneg]
      have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
      nlinarith
    intro x hx h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact mono x r hx h hr0 hlt
    · exact mono r x (by linarith) hr0 h hlt
  rw [stretch1, posRoot_eq (by linarith) hr0 huniq]
  rw [poly1_eq, sub_eq_zero] at hr0
  exact ⟨hr, hr0⟩

end Roots

/-! ## `barbell2`: the optimal map -/

section Two

/-- Edge images of the optimal map of `barbell2 n`: `A₀ ↦ S̄₀ S₁`, `Aᵢ ↦ Bᵢ` (`i ≥ 1`),
`Bᵢ ↦ Aᵢ₊₁` (`i < n - 1`), `Bₙ₋₁ ↦ A₀`, `S₀ ↦ S̄₁`, `S₁ ↦ B₀ S̄₀`. -/
def img2 (n : ℕ) (hn : 1 ≤ n) : (barbellGraph n 2).E → List (barbellGraph n 2).Letter
  | Sum.inl (Sum.inl i) => if i.val = 0 then [(S 0, false), (S 1, true)] else [(B i, true)]
  | Sum.inl (Sum.inr i) =>
    if h : i.val + 1 < n then [(A ⟨i.val + 1, h⟩, true)] else [(A ⟨0, hn⟩, true)]
  | Sum.inr j => if j = 0 then [(S 1, false)] else [(B ⟨0, hn⟩, true), (S 0, false)]

def map2 (n : ℕ) (hn : 1 ≤ n) : GraphMap (barbellGraph n 2) where
  vmap v := !v
  emap := img2 n hn
  isPath e := by
    rcases e with (i | i) | j
    · simp only [img2]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp only [img2]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp only [img2]; split_ifs <;> simp [Graph.start, Graph.finish]
  ne_nil e := by
    rcases e with (i | i) | j <;> simp only [img2] <;> split_ifs <;> simp
  isReduced e := by
    rcases e with (i | i) | j <;> simp only [img2] <;> split_ifs <;>
      simp [FreeGroup.IsReduced]

/-- Edge images of the homotopy inverse: `S₀ ↦ S̄₀ Ā₀`, `S₁ ↦ S̄₀`, `A₀ ↦ Bₙ₋₁`,
`Aᵢ ↦ Bᵢ₋₁` (`i ≥ 1`), `B₀ ↦ S₁ S̄₀ Ā₀`, `Bᵢ ↦ Aᵢ` (`i ≥ 1`). -/
def inv2img (n : ℕ) (hn : 1 ≤ n) : (barbellGraph n 2).E → List (barbellGraph n 2).Letter
  | Sum.inl (Sum.inl i) =>
    if h : i.val = 0 then [(B ⟨n - 1, by omega⟩, true)] else [(B ⟨i.val - 1, by omega⟩, true)]
  | Sum.inl (Sum.inr i) =>
    if i.val = 0 then [(S 1, true), (S 0, false), (A ⟨0, hn⟩, false)] else [(A i, true)]
  | Sum.inr j => if j = 0 then [(S 0, false), (A ⟨0, hn⟩, false)] else [(S 0, false)]

def inv2 (n : ℕ) (hn : 1 ≤ n) : GraphMap (barbellGraph n 2) where
  vmap v := !v
  emap := inv2img n hn
  isPath e := by
    rcases e with (i | i) | j
    · simp only [inv2img]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp only [inv2img]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp only [inv2img]; split_ifs <;> simp [Graph.start, Graph.finish]
  ne_nil e := by
    rcases e with (i | i) | j <;> simp only [inv2img] <;> split_ifs <;> simp
  isReduced e := by
    rcases e with (i | i) | j <;> simp only [inv2img] <;> split_ifs <;>
      simp [FreeGroup.IsReduced]

variable {n : ℕ} (hn : 1 ≤ n)

section Gen

variable {G : Graph} (f : GraphMap G)

lemma hom_single (e : G.E) (x : G.E) (h : f.emap e = [(x, true)]) :
    f.freeHom (o e) = o x := by
  rw [freeHom_of, h, mk_eq_prod]; simp

end Gen

lemma map2_A0 : (map2 n hn).freeHom (o (A ⟨0, hn⟩)) = (o (S 0))⁻¹ * o (S 1) := by
  rw [freeHom_of, mk_eq_prod]; simp [map2, img2]

lemma map2_A (i : Fin n) (h : i.val ≠ 0) : (map2 n hn).freeHom (o (A i)) = o (B i) :=
  hom_single _ _ _ (by simp [map2, img2, h])

lemma map2_B (i : Fin n) (h : i.val + 1 < n) :
    (map2 n hn).freeHom (o (B i)) = o (A ⟨i.val + 1, h⟩) :=
  hom_single _ _ _ (by simp [map2, img2, h])

lemma map2_Blast (i : Fin n) (h : i.val + 1 = n) :
    (map2 n hn).freeHom (o (B i)) = o (A ⟨0, hn⟩) :=
  hom_single _ _ _ (by simp [map2, img2, h])

lemma map2_S0 : (map2 n hn).freeHom (o (S 0)) = (o (S 1))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [map2, img2]

lemma map2_S1 : (map2 n hn).freeHom (o (S 1)) = o (B ⟨0, hn⟩) * (o (S 0))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [map2, img2]

lemma inv2_A0 : (inv2 n hn).freeHom (o (A ⟨0, hn⟩)) = o (B ⟨n - 1, by omega⟩) :=
  hom_single _ _ _ (by simp [inv2, inv2img])

lemma inv2_A (i : Fin n) (h : i.val ≠ 0) :
    (inv2 n hn).freeHom (o (A i)) = o (B ⟨i.val - 1, by omega⟩) :=
  hom_single _ _ _ (by simp [inv2, inv2img, h])

lemma inv2_B0 : (inv2 n hn).freeHom (o (B ⟨0, hn⟩)) =
    o (S 1) * (o (S 0))⁻¹ * (o (A ⟨0, hn⟩))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [inv2, inv2img, mul_assoc]

lemma inv2_B (i : Fin n) (h : i.val ≠ 0) : (inv2 n hn).freeHom (o (B i)) = o (A i) :=
  hom_single _ _ _ (by simp [inv2, inv2img, h])

lemma inv2_S0 : (inv2 n hn).freeHom (o (S 0)) = (o (S 0))⁻¹ * (o (A ⟨0, hn⟩))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [inv2, inv2img]

lemma inv2_S1 : (inv2 n hn).freeHom (o (S 1)) = (o (S 0))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [inv2, inv2img]

lemma A_eq {i j : Fin n} (h : i.val = j.val) : o (A (m := 2) i) = o (A j) := by
  rw [Fin.ext h]

lemma B_eq {i j : Fin n} (h : i.val = j.val) : o (B (m := 2) i) = o (B j) := by
  rw [Fin.ext h]

lemma map2_left_inv (x : FreeGroup (barbellGraph n 2).E) :
    (inv2 n hn).freeHom ((map2 n hn).freeHom x) = x := by
  have hcomp : (inv2 n hn).freeHom.comp (map2 n hn).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ((i | i) | j) <;> rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    · by_cases h : i.val = 0
      · have hi : i = ⟨0, hn⟩ := Fin.ext h
        subst hi
        rw [map2_A0, map_mul, map_inv, inv2_S0, inv2_S1]; group
      · rw [map2_A hn i h, inv2_B hn i h]
    · by_cases h : i.val + 1 < n
      · rw [map2_B hn i h, inv2_A hn _ (by simp)]; exact B_eq (by simp)
      · rw [map2_Blast hn i (by omega), inv2_A0]; exact B_eq (by simp; omega)
    · fin_cases j
      · show (inv2 n hn).freeHom ((map2 n hn).freeHom (o (S 0))) = o (S 0)
        rw [map2_S0, map_inv, inv2_S1, inv_inv]
      · show (inv2 n hn).freeHom ((map2 n hn).freeHom (o (S 1))) = o (S 1)
        rw [map2_S1, map_mul, map_inv, inv2_B0, inv2_S0]; group
  simpa using DFunLike.congr_fun hcomp x

lemma map2_right_inv (x : FreeGroup (barbellGraph n 2).E) :
    (map2 n hn).freeHom ((inv2 n hn).freeHom x) = x := by
  have hcomp : (map2 n hn).freeHom.comp (inv2 n hn).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ((i | i) | j) <;> rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    · by_cases h : i.val = 0
      · have hi : i = ⟨0, hn⟩ := Fin.ext h
        subst hi
        rw [inv2_A0, map2_Blast hn _ (by simp; omega)]
      · rw [inv2_A hn i h, map2_B hn _ (by simp; omega)]; exact A_eq (by simp; omega)
    · by_cases h : i.val = 0
      · have hi : i = ⟨0, hn⟩ := Fin.ext h
        subst hi
        rw [inv2_B0, map_mul, map_mul, map_inv, map_inv, map2_S1, map2_S0, map2_A0]; group
      · rw [inv2_B hn i h, map2_A hn i h]
    · fin_cases j
      · show (map2 n hn).freeHom ((inv2 n hn).freeHom (o (S 0))) = o (S 0)
        rw [inv2_S0, map_mul, map_inv, map_inv, map2_S0, map2_A0]; group
      · show (map2 n hn).freeHom ((inv2 n hn).freeHom (o (S 1))) = o (S 1)
        rw [inv2_S1, map_inv, map2_S0, inv_inv]
  simpa using DFunLike.congr_fun hcomp x

theorem map2_isHomotopyEquiv : (map2 n hn).IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse _ (inv2 n hn) (fun v => by simp [map2, inv2])
    (map2_left_inv hn) (map2_right_inv hn)

/-- A `Df`-invariant colouring: a loop direction is coloured by its reversed orientation, `S₀` by
its orientation and `S₁` by its reversed orientation. The two turns crossed by edge images,
`{S₀⁺, S₁⁺}` and `{B₀⁻, S₀⁻}`, are bichromatic. -/
def colour2 : (barbellGraph n 2).Letter → Bool
  | (Sum.inl _, b) => !b
  | (Sum.inr j, b) => if j = 0 then b else !b

lemma colour2_Df (d : (barbellGraph n 2).Letter) : colour2 ((map2 n hn).Df d) = id (colour2 d) := by
  rcases d with ⟨(i | i) | j, b⟩
  · by_cases h : i.val = 0 <;> cases b <;>
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map2, img2, h,
        FreeGroup.invRev, colour2]
  · by_cases h : i.val + 1 < n <;> cases b <;>
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map2, img2, h,
        FreeGroup.invRev, colour2]
  · fin_cases j <;> cases b <;>
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map2, img2,
        FreeGroup.invRev, colour2]

theorem map2_isTrainTrack : (map2 n hn).IsTrainTrack := by
  refine GraphMap.isTrainTrack_of_potential colour2 id Function.injective_id (colour2_Df hn)
    fun e => ?_
  rcases e with (i | i) | j <;> simp only [map2, img2] <;> split_ifs <;> simp [colour2]

lemma map2_pos {x y : (barbellGraph n 2).E} {b : Bool} (h : (y, b) ∈ (map2 n hn).emap x) :
    0 < (map2 n hn).transitionMatrix x y :=
  List.countP_pos_iff.mpr ⟨_, h, by simp⟩

/-- The transition graph has the Hamiltonian cycle
`A₀ → S₀ → S₁ → B₀ → A₁ → B₁ → ⋯ → Bₙ₋₁ → A₀`. -/
theorem map2_irreducible :
    ((map2 n hn).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen]
  set R := fun a b => 0 < (map2 n hn).transitionMatrix a b
  have arcA0 : R (A ⟨0, hn⟩) (S 0) := map2_pos hn (b := false) (by simp [map2, img2])
  have arcS0 : R (S 0) (S 1) := map2_pos hn (b := false) (by simp [map2, img2])
  have arcS1 : R (S 1) (B ⟨0, hn⟩) := map2_pos hn (b := true) (by simp [map2, img2])
  have arcA : ∀ i : Fin n, i.val ≠ 0 → R (A i) (B i) :=
    fun i h => map2_pos hn (b := true) (by simp [map2, img2, h])
  have arcB : ∀ (i : Fin n) (h : i.val + 1 < n), R (B i) (A ⟨i.val + 1, h⟩) :=
    fun i h => map2_pos hn (b := true) (by simp [map2, img2, h])
  have arcBlast : R (B ⟨n - 1, by omega⟩) (A ⟨0, hn⟩) :=
    map2_pos hn (b := true) (by
      simp only [map2, img2]; rw [dite_eq_right (show ¬(n - 1 + 1 < n) by omega)]; simp)
  -- from `S₀` every `Bᵢ` is reachable
  have fromS0B : ∀ k (h : k < n), Relation.ReflTransGen R (S 0) (B ⟨k, h⟩) := by
    intro k
    induction k with
    | zero => intro h; exact (Relation.ReflTransGen.single arcS0).tail arcS1
    | succ k ih =>
      intro h
      exact ((ih (by omega)).tail (arcB ⟨k, by omega⟩ h)).tail (arcA _ (by simp))
  have fromS0 : ∀ z, Relation.ReflTransGen R (S 0) z := by
    rintro ((i | i) | j)
    · by_cases h : i.val = 0
      · have : i = ⟨0, hn⟩ := Fin.ext h
        subst this
        exact (fromS0B _ (by omega)).tail arcBlast
      · obtain ⟨_ | k, hk⟩ := i
        · exact absurd rfl h
        · exact (fromS0B k (by omega)).tail (arcB ⟨k, by omega⟩ hk)
    · exact fromS0B i.val i.isLt
    · fin_cases j
      · rfl
      · exact Relation.ReflTransGen.single arcS0
  -- every `Bᵢ` reaches `A₀`
  have toA0B : ∀ k (i : Fin n), n - 1 - i.val = k → Relation.ReflTransGen R (B i) (A ⟨0, hn⟩) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = ⟨n - 1, by omega⟩ := by ext; simp; omega
      rw [this]
      exact Relation.ReflTransGen.single arcBlast
    | succ k ih =>
      intro i hi
      exact Relation.ReflTransGen.head (arcB i (by omega))
        (Relation.ReflTransGen.head (arcA _ (by simp)) (ih _ (by simp; omega)))
  have toA0 : ∀ x, Relation.ReflTransGen R x (A ⟨0, hn⟩) := by
    rintro ((i | i) | j)
    · by_cases h : i.val = 0
      · have : i = ⟨0, hn⟩ := Fin.ext h
        subst this; rfl
      · exact Relation.ReflTransGen.head (arcA i h) (toA0B _ i rfl)
    · exact toA0B _ i rfl
    · have hS1 : Relation.ReflTransGen R (S 1) (A ⟨0, hn⟩) :=
        Relation.ReflTransGen.head arcS1 (toA0B _ _ rfl)
      fin_cases j
      · exact Relation.ReflTransGen.head arcS0 hS1
      · exact hS1
  intro x z
  exact (Relation.TransGen.tail' (toA0 x) arcA0).trans_left (fromS0 z)

/-- The optimal map of `barbell2 n` has stretch factor `stretch2 n`: the eigenvector is
`Aᵢ ↦ λ^(2i)` (`i ≥ 1`), `A₀ ↦ λ^(2n)`, `Bᵢ ↦ λ^(2i+1)`, `S₀ ↦ λ/(λ²-1)`, `S₁ ↦ λ²/(λ²-1)`. -/
theorem map2_perronRoot :
    perronRoot (map2 n hn).transitionMatrix (map2_irreducible hn) = stretch2 n := by
  obtain ⟨hr1, hr⟩ := stretch2_spec (n := n)
  set r := stretch2 n
  have hr0 : 0 < r := by linarith
  have hd : 0 < r ^ 2 - 1 := by nlinarith
  let v : (barbellGraph n 2).E → ℝ := Sum.elim
    (Sum.elim (fun i => if i.val = 0 then r ^ (2 * n) else r ^ (2 * i.val))
      (fun i => r ^ (2 * i.val + 1)))
    (fun j => if j = 0 then r / (r ^ 2 - 1) else r ^ 2 / (r ^ 2 - 1))
  refine (perronRoot_unique _ _ v r (fun x => ?_) (fun h => ?_) (funext fun x => ?_)).symm
  · rcases x with (i | i) | j
    · simp only [v, Sum.elim_inl]; split_ifs <;> positivity
    · simp only [v, Sum.elim_inl, Sum.elim_inr]; positivity
    · simp only [v, Sum.elim_inr]; split_ifs <;> positivity
  · have := congrFun h (S 1); simp [v] at this; rcases this with h | h <;> linarith
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ y, ((map2 n hn).transitionMatrix x y : ℝ) * v y = r * v x
    simp only [GraphMap.transitionMatrix, Bouquet.sum_countP_mul]
    rcases x with (i | i) | j
    · by_cases h : i.val = 0
      · simp only [map2, img2, h, ite_true, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, v, Sum.elim_inr, Sum.elim_inl]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, add_zero]
        field_simp
        have : r ^ (2 * n) = 1 / (r - 1) := by field_simp; linarith [hr]
        rw [this]
        field_simp
        ring
      · simp [map2, img2, h, v]; ring
    · by_cases h : i.val + 1 < n
      · simp [map2, img2, h, v]; ring
      · simp [map2, img2, h, v]
        have : 2 * n = 2 * i.val + 1 + 1 := by omega
        rw [this]; ring
    · fin_cases j
      · simp [map2, img2, v]; field_simp
      · simp [map2, img2, v]; field_simp; ring

/-- **Upper bound for `barbell2`.** The optimal map is an irreducible train track map with stretch
factor `stretch2 n`, the root `> 1` of `x^(2n+1) - x^(2n) - 1`. -/
theorem map2_irreducibleTrainTrack : (map2 n hn).IsIrreducibleTrainTrack where
  homotopyEquiv := map2_isHomotopyEquiv hn
  trainTrack := map2_isTrainTrack hn
  irreducible := map2_irreducible hn
  expanding := by rw [map2_perronRoot hn]; exact stretch2_spec.1

theorem barbell2_upper (hn : 1 ≤ n) :
    ∃ (f : GraphMap (barbellGraph n 2)) (hf : f.IsIrreducibleTrainTrack),
      f.stretchFactor hf = stretch2 n :=
  ⟨map2 n hn, map2_irreducibleTrainTrack hn, map2_perronRoot hn⟩

end Two

/-! ## `barbell1`: the optimal map -/

section One

/-- Edge images of the optimal map of `barbell1 n` (`n ≥ 2`): `Aᵢ ↦ Bᵢ`, `Bᵢ ↦ Aᵢ₊₁`
(`i < n - 1`), `Bₙ₋₁ ↦ Ā₀ S B₀ S̄`, `S ↦ S̄ A₀`. -/
def img1 (n : ℕ) (hn : 2 ≤ n) : (barbellGraph n 1).E → List (barbellGraph n 1).Letter
  | Sum.inl (Sum.inl i) => [(B i, true)]
  | Sum.inl (Sum.inr i) =>
    if h : i.val + 1 < n then [(A ⟨i.val + 1, h⟩, true)]
    else [(A ⟨0, by omega⟩, false), (S 0, true), (B ⟨0, by omega⟩, true), (S 0, false)]
  | Sum.inr _ => [(S 0, false), (A ⟨0, by omega⟩, true)]

def map1 (n : ℕ) (hn : 2 ≤ n) : GraphMap (barbellGraph n 1) where
  vmap v := !v
  emap := img1 n hn
  isPath e := by
    rcases e with (i | i) | j
    · simp [img1, Graph.start, Graph.finish]
    · simp only [img1]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp [img1, Graph.start, Graph.finish]
  ne_nil e := by
    rcases e with (i | i) | j <;> simp only [img1] <;> (try split_ifs) <;> simp
  isReduced e := by
    rcases e with (i | i) | j <;> simp only [img1] <;> (try split_ifs) <;>
      simp [FreeGroup.IsReduced]

/-- Edge images of the homotopy inverse: `Bᵢ ↦ Aᵢ`, `Aᵢ ↦ Bᵢ₋₁` (`i ≥ 1`),
`A₀ ↦ B̄ₙ₋₁ S̄ A₀ S`, `S ↦ B̄ₙ₋₁ S̄ A₀`. -/
def inv1img (n : ℕ) (hn : 2 ≤ n) : (barbellGraph n 1).E → List (barbellGraph n 1).Letter
  | Sum.inl (Sum.inl i) =>
    if h : i.val = 0 then
      [(B ⟨n - 1, by omega⟩, false), (S 0, false), (A ⟨0, by omega⟩, true), (S 0, true)]
    else [(B ⟨i.val - 1, by omega⟩, true)]
  | Sum.inl (Sum.inr i) => [(A i, true)]
  | Sum.inr _ => [(B ⟨n - 1, by omega⟩, false), (S 0, false), (A ⟨0, by omega⟩, true)]

def inv1 (n : ℕ) (hn : 2 ≤ n) : GraphMap (barbellGraph n 1) where
  vmap v := !v
  emap := inv1img n hn
  isPath e := by
    rcases e with (i | i) | j
    · simp only [inv1img]; split_ifs <;> simp [Graph.start, Graph.finish]
    · simp [inv1img, Graph.start, Graph.finish]
    · simp [inv1img, Graph.start, Graph.finish]
  ne_nil e := by
    rcases e with (i | i) | j <;> simp only [inv1img] <;> (try split_ifs) <;> simp
  isReduced e := by
    rcases e with (i | i) | j <;> simp only [inv1img] <;> (try split_ifs) <;>
      simp [FreeGroup.IsReduced]

variable {n : ℕ} (hn : 2 ≤ n)

lemma map1_A (i : Fin n) : (map1 n hn).freeHom (o (A i)) = o (B i) :=
  hom_single _ _ _ (by simp [map1, img1])

lemma map1_B (i : Fin n) (h : i.val + 1 < n) :
    (map1 n hn).freeHom (o (B i)) = o (A ⟨i.val + 1, h⟩) :=
  hom_single _ _ _ (by simp [map1, img1, h])

lemma map1_Blast (i : Fin n) (h : i.val + 1 = n) :
    (map1 n hn).freeHom (o (B i)) =
      (o (A ⟨0, by omega⟩))⁻¹ * o (S 0) * o (B ⟨0, by omega⟩) * (o (S 0))⁻¹ := by
  rw [freeHom_of, mk_eq_prod]; simp [map1, img1, show ¬(i.val + 1 < n) by omega, mul_assoc]

lemma map1_S : (map1 n hn).freeHom (o (S 0)) = (o (S 0))⁻¹ * o (A ⟨0, by omega⟩) := by
  rw [freeHom_of, mk_eq_prod]; simp [map1, img1]

lemma inv1_A0 : (inv1 n hn).freeHom (o (A ⟨0, by omega⟩)) =
    (o (B ⟨n - 1, by omega⟩))⁻¹ * (o (S 0))⁻¹ * o (A ⟨0, by omega⟩) * o (S 0) := by
  rw [freeHom_of, mk_eq_prod]; simp [inv1, inv1img, mul_assoc]

lemma inv1_A (i : Fin n) (h : i.val ≠ 0) :
    (inv1 n hn).freeHom (o (A i)) = o (B ⟨i.val - 1, by omega⟩) :=
  hom_single _ _ _ (by simp [inv1, inv1img, h])

lemma inv1_B (i : Fin n) : (inv1 n hn).freeHom (o (B i)) = o (A i) :=
  hom_single _ _ _ (by simp [inv1, inv1img])

lemma inv1_S : (inv1 n hn).freeHom (o (S 0)) =
    (o (B ⟨n - 1, by omega⟩))⁻¹ * (o (S 0))⁻¹ * o (A ⟨0, by omega⟩) := by
  rw [freeHom_of, mk_eq_prod]; simp [inv1, inv1img, mul_assoc]

lemma A1_eq {i j : Fin n} (h : i.val = j.val) : o (A (m := 1) i) = o (A j) := by
  rw [Fin.ext h]

lemma B1_eq {i j : Fin n} (h : i.val = j.val) : o (B (m := 1) i) = o (B j) := by
  rw [Fin.ext h]

lemma map1_left_inv (x : FreeGroup (barbellGraph n 1).E) :
    (inv1 n hn).freeHom ((map1 n hn).freeHom x) = x := by
  have hcomp : (inv1 n hn).freeHom.comp (map1 n hn).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ((i | i) | j) <;> rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    · rw [map1_A, inv1_B]
    · by_cases h : i.val + 1 < n
      · rw [map1_B hn i h, inv1_A hn _ (by simp)]; exact B1_eq (by simp)
      · rw [map1_Blast hn i (by omega), map_mul, map_mul, map_mul, map_inv, map_inv, inv1_A0,
          inv1_S, inv1_B, B1_eq (j := i) (show n - 1 = i.val by omega)]
        group
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      show (inv1 n hn).freeHom ((map1 n hn).freeHom (o (S 0))) = o (S 0)
      rw [map1_S, map_mul, map_inv, inv1_S, inv1_A0]; group
  simpa using DFunLike.congr_fun hcomp x

lemma map1_right_inv (x : FreeGroup (barbellGraph n 1).E) :
    (map1 n hn).freeHom ((inv1 n hn).freeHom x) = x := by
  have hlast : (map1 n hn).freeHom (o (B ⟨n - 1, by omega⟩)) =
      (o (A ⟨0, by omega⟩))⁻¹ * o (S 0) * o (B ⟨0, by omega⟩) * (o (S 0))⁻¹ :=
    map1_Blast hn _ (by simp; omega)
  have hcomp : (map1 n hn).freeHom.comp (inv1 n hn).freeHom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ((i | i) | j) <;> rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    · by_cases h : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h
        rw [hi]
        rw [inv1_A0, map_mul, map_mul, map_mul, map_inv, map_inv, hlast, map1_S, map1_A]; group
      · rw [inv1_A hn i h, map1_B hn _ (by simp; omega)]; exact A1_eq (by simp; omega)
    · rw [inv1_B, map1_A]
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      show (map1 n hn).freeHom ((inv1 n hn).freeHom (o (S 0))) = o (S 0)
      rw [inv1_S, map_mul, map_mul, map_inv, map_inv, hlast, map1_S, map1_A]; group
  simpa using DFunLike.congr_fun hcomp x

theorem map1_isHomotopyEquiv : (map1 n hn).IsHomotopyEquiv :=
  GraphMap.isHomotopyEquiv_of_inverse _ (inv1 n hn) (fun v => by simp [map1, inv1])
    (map1_left_inv hn) (map1_right_inv hn)

/-- A phase in `ℤ/(2n+2)` (represented in `{0, …, 2n+1}`) that `Df` advances by one:
`Aᵢ⁻ ↦ 2i`, `Bᵢ⁻ ↦ 2i+1`, `Aᵢ⁺ ↦ 2i+2`, `Bᵢ⁺ ↦ 2i+3`, `S⁺ ↦ 2n`, `S⁻ ↦ 2n+1`. -/
def phase1 (n : ℕ) : (barbellGraph n 1).Letter → ℕ
  | (Sum.inl (Sum.inl i), b) => 2 * i.val + if b then 2 else 0
  | (Sum.inl (Sum.inr i), b) => 2 * i.val + if b then 3 else 1
  | (Sum.inr _, b) => if b then 2 * n else 2 * n + 1

/-- The shift `k ↦ k + 1 (mod 2n + 2)` on `{0, …, 2n+1}`, extended injectively to `ℕ`. -/
def shift1 (n : ℕ) (k : ℕ) : ℕ := if k = 2 * n + 1 then 0 else k + 1

lemma shift1_injective : Function.Injective (shift1 n) := by
  intro a b h
  simp only [shift1] at h
  split_ifs at h <;> omega

lemma phase1_Df (d : (barbellGraph n 1).Letter) :
    phase1 n ((map1 n hn).Df d) = shift1 n (phase1 n d) := by
  rcases d with ⟨(i | i) | j, b⟩
  · cases b <;> simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map1, img1,
      FreeGroup.invRev, phase1, shift1] <;> omega
  · by_cases h : i.val + 1 < n <;> cases b <;>
      simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map1, img1, h,
        FreeGroup.invRev, phase1, shift1] <;> (try split_ifs) <;> omega
  · cases b <;> simp [GraphMap.Df, PathMap.letterImage, GraphMap.toPathMap, map1, img1,
      FreeGroup.invRev, phase1, shift1]

theorem map1_isTrainTrack : (map1 n hn).IsTrainTrack := by
  refine GraphMap.isTrainTrack_of_potential (phase1 n) (shift1 n) shift1_injective
    (phase1_Df hn) fun e => ?_
  rcases e with (i | i) | j
  · simp [map1, img1]
  · simp only [map1, img1]; split_ifs
    · simp
    · simp [phase1]; omega
  · simp [map1, img1, phase1]; omega

lemma map1_pos {x y : (barbellGraph n 1).E} {b : Bool} (h : (y, b) ∈ (map1 n hn).emap x) :
    0 < (map1 n hn).transitionMatrix x y :=
  List.countP_pos_iff.mpr ⟨_, h, by simp⟩

/-- The transition graph has the Hamiltonian cycle `A₀ → B₀ → A₁ → ⋯ → Bₙ₋₁ → S → A₀`. -/
theorem map1_irreducible :
    ((map1 n hn).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen]
  set R := fun a b => 0 < (map1 n hn).transitionMatrix a b
  have arcA : ∀ i : Fin n, R (A i) (B i) := fun i => map1_pos hn (b := true) (by simp [map1, img1])
  have arcB : ∀ (i : Fin n) (h : i.val + 1 < n), R (B i) (A ⟨i.val + 1, h⟩) :=
    fun i h => map1_pos hn (b := true) (by simp [map1, img1, h])
  have himg : (map1 n hn).emap (B ⟨n - 1, by omega⟩) =
      [(A ⟨0, by omega⟩, false), (S 0, true), (B ⟨0, by omega⟩, true), (S 0, false)] := by
    simp only [map1, img1]; rw [dite_eq_right (show ¬(n - 1 + 1 < n) by omega)]
  have arcBlast : R (B ⟨n - 1, by omega⟩) (A ⟨0, by omega⟩) :=
    map1_pos hn (b := false) (by rw [himg]; simp)
  have arcBS : R (B ⟨n - 1, by omega⟩) (S 0) := map1_pos hn (b := true) (by rw [himg]; simp)
  have arcS : R (S 0) (A ⟨0, by omega⟩) := map1_pos hn (b := true) (by simp [map1, img1])
  have fromA0 : ∀ k (h : k < n), Relation.ReflTransGen R (A ⟨0, by omega⟩) (A ⟨k, h⟩) ∧
      Relation.ReflTransGen R (A ⟨0, by omega⟩) (B ⟨k, h⟩) := by
    intro k
    induction k with
    | zero => intro h; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.single (arcA _)⟩
    | succ k ih =>
      intro h
      have hA := (ih (by omega)).2.tail (arcB ⟨k, by omega⟩ h)
      exact ⟨hA, hA.tail (arcA _)⟩
  have toA0B : ∀ k (i : Fin n), n - 1 - i.val = k →
      Relation.ReflTransGen R (B i) (A ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have : i = ⟨n - 1, by omega⟩ := by ext; simp; omega
      rw [this]
      exact Relation.ReflTransGen.single arcBlast
    | succ k ih =>
      intro i hi
      exact Relation.ReflTransGen.head (arcB i (by omega))
        (Relation.ReflTransGen.head (arcA _) (ih _ (by simp; omega)))
  have toA0 : ∀ x, Relation.ReflTransGen R x (A ⟨0, by omega⟩) := by
    rintro ((i | i) | j)
    · exact Relation.ReflTransGen.head (arcA i) (toA0B _ i rfl)
    · exact toA0B _ i rfl
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      exact Relation.ReflTransGen.single arcS
  have fromA0' : ∀ z, Relation.ReflTransGen R (A ⟨0, by omega⟩) z := by
    rintro ((i | i) | j)
    · exact (fromA0 i.val i.isLt).1
    · exact (fromA0 i.val i.isLt).2
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      exact (fromA0 (n - 1) (by omega)).2.tail arcBS
  intro x z
  exact (Relation.TransGen.tail' (toA0 x) (arcA _)).trans_left
    ((toA0B _ _ rfl).trans (fromA0' z))

/-- The optimal map of `barbell1 n` has stretch factor `stretch1 n`: the eigenvector is
`Aᵢ ↦ λ^(2i)`, `Bᵢ ↦ λ^(2i+1)`, `S ↦ 1/(λ-1)`. -/
theorem map1_perronRoot :
    perronRoot (map1 n hn).transitionMatrix (map1_irreducible hn) = stretch1 n := by
  obtain ⟨hr1, hr⟩ := stretch1_spec hn
  set r := stretch1 n
  have hr0 : 0 < r := by linarith
  have hd : 0 < r - 1 := by linarith
  let v : (barbellGraph n 1).E → ℝ := Sum.elim
    (Sum.elim (fun i => r ^ (2 * i.val)) (fun i => r ^ (2 * i.val + 1))) (fun _ => 1 / (r - 1))
  refine (perronRoot_unique _ _ v r (fun x => ?_) (fun h => ?_) (funext fun x => ?_)).symm
  · rcases x with (i | i) | j
    · simp only [v, Sum.elim_inl]; positivity
    · simp only [v, Sum.elim_inl, Sum.elim_inr]; positivity
    · simp only [v, Sum.elim_inr]; positivity
  · have := congrFun h (S 0); simp [v] at this; linarith
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ y, ((map1 n hn).transitionMatrix x y : ℝ) * v y = r * v x
    simp only [GraphMap.transitionMatrix, Bouquet.sum_countP_mul]
    rcases x with (i | i) | j
    · simp [map1, img1, v]; ring
    · by_cases h : i.val + 1 < n
      · simp [map1, img1, h, v]; ring
      · simp [map1, img1, h, v]
        have h2 : 2 * i.val + 1 + 1 = 2 * n := by omega
        rw [← pow_succ', h2]
        field_simp
        linear_combination -hr
    · simp [map1, img1, v]; field_simp; ring

/-- **Upper bound for `barbell1`.** The optimal map is an irreducible train track map with stretch
factor `stretch1 n`, the root `> 1` of `x^(2n+1) - x^(2n) - x² - 1`. -/
theorem map1_irreducibleTrainTrack : (map1 n hn).IsIrreducibleTrainTrack where
  homotopyEquiv := map1_isHomotopyEquiv hn
  trainTrack := map1_isTrainTrack hn
  irreducible := map1_irreducible hn
  expanding := by rw [map1_perronRoot hn]; exact (stretch1_spec hn).1

theorem barbell1_upper (hn : 2 ≤ n) :
    ∃ (f : GraphMap (barbellGraph n 1)) (hf : f.IsIrreducibleTrainTrack),
      f.stretchFactor hf = stretch1 n :=
  ⟨map1 n hn, map1_irreducibleTrainTrack hn, map1_perronRoot hn⟩

end One

end Barbell
