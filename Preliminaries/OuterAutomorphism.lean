import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Conj

/-!
# Outer automorphism groups and `Out(Fₙ)`

For a group `G`, the inner automorphisms `x ↦ g x g⁻¹` form a normal subgroup `innerAut G` of the
automorphism group `MulAut G`, and the *outer automorphism group* is the quotient
`OuterAut G = Aut(G) / Inn(G)`. For the free group of rank `n` this is `Out(Fₙ)`:
`OutFn n = OuterAut (FreeGroup (Fin n))`.

An outer automorphism does not act on elements of `G`, but it does act on conjugacy classes
(`OuterAut.conjClassesHom`, and the induced `MulAction` on `ConjClasses G`). For `Fₙ` these are
the conjugacy classes `[[γ]]` whose word lengths define polynomial and exponential growth, and which
correspond to circuits in a marked graph.

Abelianizing `Fₙ` gives the homomorphism `OutFn.toGL : Out(Fₙ) →* GL(n, ℤ)`: the matrix of `φ` has
`(i, j)` entry the exponent sum of the generator `xᵢ` in `φ(xⱼ)`. Inner automorphisms have the
identity matrix since exponent sums are conjugation invariant.

## Main definitions

* `innerAut G`: the inner automorphisms, a normal subgroup of `MulAut G`
* `OuterAut G`, `OuterAut.mk : MulAut G →* OuterAut G`, `OuterAut.lift`
* `OuterAut.conjClassesHom : OuterAut G →* Equiv.Perm (ConjClasses G)`
* `OutFn n`: the outer automorphism group of the free group on `n` generators
* `OutFn.expSum`, `OutFn.autMatrix`, `OutFn.toGL : OutFn n →* GL (Fin n) ℤ`

## Main results

* `OuterAut.mk_surjective`, `OuterAut.ker_mk`, `OuterAut.mk_eq_one_iff`, `OuterAut.mk_eq_mk_iff`
* `OuterAut.smul_mk`: `[φ] • [[x]] = [[φ x]]`
* `OutFn.expSum_comp`: exponent sums of `φ(w)` are the matrix of `φ` applied to those of `w`
* `OutFn.toGL_mk`
* `OutFn.mk_invertGens_ne_one`, `Nontrivial (OutFn n)` for `n ≥ 1` (inverting every generator acts
  by `-1` on `H₁`)
-/

section InnerAut

variable (G : Type*) [Group G]

/-- The inner automorphisms `x ↦ g x g⁻¹` of `G`. -/
def innerAut : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range

variable {G}

lemma mem_innerAut {φ : MulAut G} : φ ∈ innerAut G ↔ ∃ g, MulAut.conj g = φ := Iff.rfl

/-- Conjugating an inner automorphism by an automorphism: `φ ∘ (g · g⁻¹) ∘ φ⁻¹ = (φ g · (φ g)⁻¹)`. -/
lemma MulAut.mul_conj_mul_inv (φ : MulAut G) (g : G) :
    φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g) := by
  ext x
  simp [MulAut.conj_apply]

instance innerAut.normal : (innerAut G).Normal :=
  ⟨by rintro _ ⟨g, rfl⟩ φ; exact ⟨φ g, (MulAut.mul_conj_mul_inv φ g).symm⟩⟩

end InnerAut

/-- The **outer automorphism group** `Out(G) = Aut(G) / Inn(G)`. -/
def OuterAut (G : Type*) [Group G] : Type _ := MulAut G ⧸ innerAut G

namespace OuterAut

variable {G : Type*} [Group G]

instance : Group (OuterAut G) := inferInstanceAs (Group (MulAut G ⧸ innerAut G))

/-- The outer class of an automorphism. -/
def mk : MulAut G →* OuterAut G := QuotientGroup.mk' (innerAut G)

lemma mk_surjective : Function.Surjective (mk : MulAut G →* OuterAut G) :=
  QuotientGroup.mk'_surjective _

lemma ker_mk : (mk : MulAut G →* OuterAut G).ker = innerAut G := QuotientGroup.ker_mk' _

lemma mk_eq_one_iff {φ : MulAut G} : mk φ = 1 ↔ ∃ g, MulAut.conj g = φ := by
  rw [← MonoidHom.mem_ker, ker_mk]
  rfl

@[simp] lemma mk_conj (g : G) : mk (MulAut.conj g) = 1 := mk_eq_one_iff.mpr ⟨g, rfl⟩

/-- Two automorphisms have the same outer class iff they differ by an inner automorphism. -/
lemma mk_eq_mk_iff {φ ψ : MulAut G} : mk φ = mk ψ ↔ ∃ g, ψ = φ * MulAut.conj g := by
  change (QuotientGroup.mk φ : MulAut G ⧸ innerAut G) = QuotientGroup.mk ψ ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hg, mul_inv_cancel_left]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, by rw [inv_mul_cancel_left]⟩

/-- A homomorphism from `Aut(G)` that kills the inner automorphisms factors through `Out(G)`. -/
def lift {H : Type*} [Group H] (F : MulAut G →* H) (hF : ∀ g, F (MulAut.conj g) = 1) :
    OuterAut G →* H :=
  QuotientGroup.lift (innerAut G) F (by rintro _ ⟨g, rfl⟩; exact hF g)

@[simp] lemma lift_mk {H : Type*} [Group H] (F : MulAut G →* H) (hF : ∀ g, F (MulAut.conj g) = 1)
    (φ : MulAut G) : lift F hF (mk φ) = F φ := rfl

/-! ## The action on conjugacy classes -/

/-- Automorphisms permute conjugacy classes. -/
def autConjClasses : MulAut G →* Equiv.Perm (ConjClasses G) where
  toFun φ :=
    { toFun := ConjClasses.map φ.toMonoidHom
      invFun := ConjClasses.map φ.symm.toMonoidHom
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        change ConjClasses.mk (φ.symm (φ x)) = _
        simp
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
        change ConjClasses.mk (φ (φ.symm x)) = _
        simp }
  map_one' := by
    ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rfl
  map_mul' φ ψ := by
    ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rfl

/-- Outer automorphisms permute conjugacy classes. -/
def conjClassesHom : OuterAut G →* Equiv.Perm (ConjClasses G) :=
  lift autConjClasses fun g => by
    ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (MulAut.conj g x) = ConjClasses.mk x
    rw [MulAut.conj_apply, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨g, rfl⟩).symm

instance : MulAction (OuterAut G) (ConjClasses G) := MulAction.compHom _ conjClassesHom

@[simp] lemma smul_mk (φ : MulAut G) (x : G) :
    mk φ • ConjClasses.mk x = ConjClasses.mk (φ x) := rfl

end OuterAut

/-! ## `Out(Fₙ)` -/

/-- **`Out(Fₙ)`**, the outer automorphism group of the free group of rank `n`. -/
abbrev OutFn (n : ℕ) : Type := OuterAut (FreeGroup (Fin n))

namespace OutFn

variable {n : ℕ}

/-- The exponent sum of the generator `xᵢ` in a word (the `i`-th coordinate of its image in the
abelianization `ℤⁿ`). -/
def expSum (i : Fin n) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)

@[simp] lemma expSum_of (i j : Fin n) :
    expSum i (FreeGroup.of j) = Multiplicative.ofAdd (if j = i then 1 else 0) :=
  FreeGroup.lift_apply_of

/-- A fixed integer combination of exponent sums, as a homomorphism. -/
def combo (c : Fin n → ℤ) : FreeGroup (Fin n) →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (∑ k, c k * Multiplicative.toAdd (expSum k w))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, ofAdd_add]

/-- The integer matrix of an automorphism of `Fₙ` acting on the abelianization `ℤⁿ`: the `(i, j)`
entry is the exponent sum of `xᵢ` in `φ(xⱼ)`. -/
def autMatrixFun (φ : MulAut (FreeGroup (Fin n))) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Multiplicative.toAdd (expSum i (φ (FreeGroup.of j)))

/-- Exponent sums of `φ(w)` are the matrix of `φ` applied to the exponent sums of `w`. -/
lemma expSum_comp (φ : MulAut (FreeGroup (Fin n))) (i : Fin n) :
    (expSum i).comp φ.toMonoidHom = combo (autMatrixFun φ i) := by
  refine FreeGroup.ext_hom _ _ fun m => ?_
  change expSum i (φ (FreeGroup.of m)) = Multiplicative.ofAdd
    (∑ k, autMatrixFun φ i k * Multiplicative.toAdd (expSum k (FreeGroup.of m)))
  simp only [expSum_of, toAdd_ofAdd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

/-- The action of `Aut(Fₙ)` on the abelianization `ℤⁿ`, as integer matrices. -/
def autMatrix : MulAut (FreeGroup (Fin n)) →* Matrix (Fin n) (Fin n) ℤ where
  toFun := autMatrixFun
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst h; simp [autMatrixFun]
    · simp [autMatrixFun, h, Ne.symm h]
  map_mul' φ ψ := by
    ext i j
    have := congrArg Multiplicative.toAdd (DFunLike.congr_fun (expSum_comp φ i) (ψ (FreeGroup.of j)))
    simpa [combo, autMatrixFun, Matrix.mul_apply] using this

lemma autMatrix_apply (φ : MulAut (FreeGroup (Fin n))) (i j : Fin n) :
    autMatrix φ i j = Multiplicative.toAdd (expSum i (φ (FreeGroup.of j))) := rfl

/-- Inner automorphisms act trivially on the abelianization. -/
@[simp] lemma autMatrix_conj (g : FreeGroup (Fin n)) : autMatrix (MulAut.conj g) = 1 := by
  rw [← autMatrix.map_one]
  ext i j
  simp [autMatrix_apply, MulAut.conj_apply]

/-- The action of `Aut(Fₙ)` on `H₁(Fₙ) = ℤⁿ`, in `GL(n, ℤ)`. -/
def autGL : MulAut (FreeGroup (Fin n)) →* GL (Fin n) ℤ := autMatrix.toHomUnits

/-- **The homomorphism `Out(Fₙ) → GL(n, ℤ)`** given by the action on the abelianization. -/
def toGL : OutFn n →* GL (Fin n) ℤ :=
  OuterAut.lift autGL fun g => Units.ext (by simp [autGL])

@[simp] lemma toGL_mk (φ : MulAut (FreeGroup (Fin n))) :
    ((toGL (OuterAut.mk φ) : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = autMatrix φ := rfl

/-! ## Sanity check: `Out(Fₙ)` is nontrivial for `n ≥ 1` -/

/-- The automorphism of `Fₙ` inverting every generator. -/
def invertGens : MulAut (FreeGroup (Fin n)) :=
  let σ : FreeGroup (Fin n) →* FreeGroup (Fin n) := FreeGroup.lift fun i => (FreeGroup.of i)⁻¹
  have h : σ.comp σ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by simp [σ]
  MonoidHom.toMulEquiv σ σ h h

lemma autMatrix_invertGens : autMatrix (invertGens (n := n)) = -1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [autMatrix_apply, invertGens]
  · simp [autMatrix_apply, invertGens, h, Ne.symm h]

/-- The class of `invertGens` acts by `-1` on `H₁`, so it is a nontrivial outer automorphism. -/
lemma mk_invertGens_ne_one [NeZero n] : OuterAut.mk (invertGens (n := n)) ≠ 1 := by
  intro h1
  have := congrArg (fun x => ((toGL x : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) 0 0) h1
  simp [autMatrix_invertGens] at this

instance [NeZero n] : Nontrivial (OutFn n) := ⟨⟨_, _, mk_invertGens_ne_one⟩⟩

end OutFn
