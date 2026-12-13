import PerronFrobenius.Walks

/-!
# A Perron-root lower bound with two odd roots

Let `A` be an irreducible nonnegative integer matrix with two distinct *roots* `s`, `o` and
`m = card ι - 2` other vertices. Suppose that
* each root row has an odd number of entries in the root columns,
* each other row has an even number of entries in the root columns, and
* a non-root row whose root entries are exactly two copies of one root has an arc to a non-root.

Then the Perron root is at least the root `μ > 1` of `μ^m (μ - 1) = 1`
(`le_perronRoot_two_roots`).

These are the parity constraints that a homotopy equivalence of a barbell graph imposes on its
transition matrix, with the two stems as roots. The proof builds a test vector from at most two
shortest walks through non-roots (`Walks.walkVec`) and checks the two root inequalities.
-/

open Matrix Finset

namespace Walks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℕ} {R : Finset ι} {p : ι → ℝ}
  {μ : ℝ} {W : Finset (List ι)}

lemma self_mem_suffixes {w : List ι} (hw : w ∈ W) (hne : w ≠ []) : w ∈ suffixes W :=
  mem_suffixes.mpr ⟨hne, w, hw, List.suffix_refl w⟩

lemma sum_term_le_walkVec (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 0 < μ) {v : ι} (hv : v ∉ R)
    (S : Finset (List ι)) (hS : ∀ σ ∈ S, σ ∈ W ∧ σ ≠ [] ∧ σ.head? = some v) :
    ∑ σ ∈ S, term A R p μ σ ≤ walkVec A R p μ W v := by
  simp only [walkVec, hv, ite_false]
  refine sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) (fun σ _ _ => term_nonneg hp hμ σ)
  obtain ⟨h1, h2, h3⟩ := hS σ hσ
  exact mem_filter.mpr ⟨self_mem_suffixes h1 h2, h3⟩

lemma term_le_walkVec (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 0 < μ) {v : ι} (hv : v ∉ R) {σ : List ι}
    (hσ : σ ∈ W) (hne : σ ≠ []) (hh : σ.head? = some v) :
    term A R p μ σ ≤ walkVec A R p μ W v := by
  simpa using sum_term_le_walkVec hp hμ hv {σ} (by simpa using ⟨hσ, hne, hh⟩)

lemma le_term (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 1 ≤ μ) {σ : List ι} {x : ι}
    (h : σ.getLast? = some x) {k : ℕ} (hk : σ.length ≤ k) :
    μ⁻¹ ^ k * rootVal A R p x ≤ term A R p μ σ := by
  rw [term, h]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hμ) hk) (rootVal_nonneg hp x)

lemma le_mulVec_walkVec (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 0 < μ) {r s o u : ι} (hs : s ∈ R)
    (ho : o ∈ R) (hso : s ≠ o) (hu : u ∉ R) :
    (A r s : ℝ) * p s + A r o * p o + A r u * walkVec A R p μ W u ≤
      ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ walkVec A R p μ W) r := by
  have hus : u ≠ s := fun h => hu (h ▸ hs)
  have huo : u ≠ o := fun h => hu (h ▸ ho)
  have key : ∑ j ∈ ({s, o, u} : Finset ι), (A r j : ℝ) * walkVec A R p μ W j ≤
      ∑ j, (A r j : ℝ) * walkVec A R p μ W j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (walkVec_nonneg hp hμ j)
  rw [sum_insert (by simp [hso, hus.symm]), sum_insert (by simp [huo.symm]), sum_singleton]
    at key
  simp only [walkVec, hs, ho, ite_true] at key
  simpa [mulVec, dotProduct, walkVec, add_assoc] using key

omit [Fintype ι] in
/-- A root that reaches a non-root has an arc to a non-root. -/
lemma exists_exit {a b : ι} (h : Relation.TransGen (fun a b => 0 < A a b) a b) (ha : a ∈ R)
    (hb : b ∉ R) : ∃ r ∈ R, ∃ u, u ∉ R ∧ 0 < A r u := by
  revert hb
  induction h with
  | @single b hab => exact fun hb => ⟨a, ha, b, hb, hab⟩
  | @tail b c _ hbc ih =>
    intro hc
    by_cases hb : b ∈ R
    · exact ⟨b, hb, c, hc, hbc⟩
    · exact ih hb

/-- The arithmetic of the first case: `(1 + e)² ≤ a (1 + e) + b + e (c (1 + e) + d)`. -/
lemma ineq_caseI {a b c d : ℕ} {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hab : 1 ≤ a + b)
    (hcd : 2 ≤ c + d) (h : a = 0 → c = 0 → 4 ≤ d) :
    (1 + e) * (1 + e) ≤ a * (1 + e) + b + e * (c * (1 + e) + d) := by
  have hcd' : (2 : ℝ) ≤ c + d := by exact_mod_cast hcd
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have : (4 : ℝ) ≤ d := by exact_mod_cast h rfl rfl
      push_cast
      nlinarith
    · have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hcd' he.le,
        mul_le_mul_of_nonneg_left hc' (mul_nonneg he.le he.le)]
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_left hcd' he.le, mul_le_mul_of_nonneg_right ha' (by linarith :
      (0 : ℝ) ≤ 1 + e), mul_nonneg (mul_nonneg he.le hc0) he.le, mul_le_mul_of_nonneg_left he1 he.le]

/-- The two-root bound when the root `s` has an arc to a non-root `u₀`. -/
theorem le_perronRoot_two_roots_aux [Nonempty ι]
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) {s o : ι} (hso : s ≠ o)
    (h1s : Odd (A s s + A s o)) (h1o : Odd (A o s + A o o))
    (h2 : ∀ x, x ≠ s → x ≠ o → Even (A x s + A x o))
    (h3 : ∀ x, x ≠ s → x ≠ o → (A x s = 2 ∧ A x o = 0 ∨ A x s = 0 ∧ A x o = 2) →
      ∃ z, z ≠ s ∧ z ≠ o ∧ 0 < A x z)
    {μ : ℝ} (hμ : 1 < μ) (hμm : μ ^ (Fintype.card ι - 2) * (μ - 1) = 1)
    {u₀ : ι} (hu₀s : u₀ ≠ s) (hu₀o : u₀ ≠ o) (hsu₀ : 0 < A s u₀) :
    μ ≤ perronRoot A hA := by
  classical
  set R : Finset ι := {s, o} with hRdef
  have hmemR : ∀ x, x ∈ R ↔ x = s ∨ x = o := fun x => by simp [R]
  have hsR : s ∈ R := by simp [R]
  have hoR : o ∈ R := by simp [R]
  have hu₀ : u₀ ∉ R := by simp [R, hu₀s, hu₀o]
  set m := (univ.filter fun x => x ∉ R).card with hm
  have hmc : m = Fintype.card ι - 2 := by
    have : (univ.filter fun x => x ∉ R) = Rᶜ := by ext; simp
    rw [hm, this, card_compl, card_pair hso]
  rw [← hmc] at hμm
  have hμ0 : 0 < μ := by linarith
  have he1 : μ - 1 ≤ 1 := by nlinarith [one_le_pow₀ (n := m) hμ.le]
  have hinv : μ⁻¹ ^ m = μ - 1 := by
    rw [inv_pow]; exact (eq_inv_of_mul_eq_one_right hμm).symm
  have hinv2 : μ⁻¹ ^ (2 * m) = (μ - 1) * (μ - 1) := by rw [pow_mul', hinv, sq]
  have hT := (isIrreducible_nat_iff_transGen A).mp hA
  have hrootVal : ∀ (p : ι → ℝ) x, rootVal A R p x = A x s * p s + A x o * p o :=
    fun p x => by simp [rootVal, R, sum_pair hso]
  have stem2 : ∀ y, y ∉ R → ∀ r ∈ R, 0 < A y r → 2 ≤ A y s + A y o := by
    intro y hy r hr hyr
    have hys : y ≠ s := fun h => hy (h ▸ hsR)
    have hyo : y ≠ o := fun h => hy (h ▸ hoR)
    obtain ⟨k, hk⟩ := h2 y hys hyo
    rcases (hmemR r).mp hr with h | h <;> rw [h] at hyr <;> omega
  -- the walk `P` from `u₀` to a vertex `x` with an arc into the roots
  obtain ⟨w, hw⟩ := exists_goodWalk_of_reach hu₀ hsR (hT u₀ s)
  obtain ⟨P, ⟨hPh, hPc, hPR, x, hPl, r, hr, hxr⟩, hPlen⟩ := exists_short_goodWalk hw
  rw [← hm] at hPlen
  have hPne : P ≠ [] := by rintro rfl; simp at hPh
  have hxR : x ∉ R := hPR x (List.mem_of_getLast? hPl)
  have hxs : x ≠ s := fun h => hxR (h ▸ hsR)
  have hxo : x ≠ o := fun h => hxR (h ▸ hoR)
  have hx2 := stem2 x hxR r hr hxr
  have hx2' : (2 : ℝ) ≤ A x s + A x o := by exact_mod_cast hx2
  by_cases hos : 0 < A o s
  · -- Case I: `o` has an arc to `s`; weights `p s = μ`, `p o = 1`
    set p : ι → ℝ := fun t => if t = s then μ else 1 with hp_def
    have hps : p s = μ := by simp [p]
    have hpo : p o = 1 := by simp [p, hso.symm]
    have hp : ∀ t ∈ R, 0 ≤ p t := fun t _ => by simp only [p]; split_ifs <;> linarith
    have hTx : (μ - 1) * 2 ≤ (μ - 1) * (A x s * μ + A x o) := by
      have : (A x s : ℝ) ≤ A x s * μ := le_mul_of_one_le_right (Nat.cast_nonneg _) hμ.le
      nlinarith
    have hPterm : ∀ W : Finset (List ι), P ∈ W →
        (μ - 1) * (A x s * μ + A x o) ≤ walkVec A R p μ W u₀ := fun W hPW => by
      have h := le_term (A := A) hp hμ.le hPl hPlen
      rw [hinv, hrootVal, hps, hpo, mul_one] at h
      exact h.trans (term_le_walkVec hp hμ0 hu₀ hPW hPne hPh)
    have finish : ∀ W : Finset (List ι), (∀ w ∈ W, w.IsChain fun a b => 0 < A a b) →
        (∀ w ∈ W, ∀ y ∈ w, y ∉ R) →
        μ * p s ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ walkVec A R p μ W) s →
        μ ≤ perronRoot A hA := by
      intro W hW hWR hs
      refine le_perronRoot_of_walks hA hμ0 hp s hsR (by rw [hps]; exact hμ0) hW hWR ?_
      intro r hr
      rcases (hmemR r).mp hr with h | h <;> rw [h]
      · exact hs
      · have key := le_mulVec_walkVec (A := A) (W := W) (r := o) hp hμ0 hsR hoR hso hu₀
        have h0 : 0 ≤ (A o u₀ : ℝ) * walkVec A R p μ W u₀ :=
          mul_nonneg (Nat.cast_nonneg _) (walkVec_nonneg hp hμ0 _)
        have hos' : (1 : ℝ) ≤ A o s := by exact_mod_cast hos
        have h00 : (0 : ℝ) ≤ A o o := Nat.cast_nonneg _
        rw [hps, hpo] at key
        rw [hpo]
        nlinarith [mul_le_mul_of_nonneg_right hos' hμ0.le]
    have hsu₀' : (1 : ℝ) ≤ A s u₀ := by exact_mod_cast hsu₀
    by_cases hspecial : A s s = 0 ∧ A x s = 0 ∧ A x o = 2
    · obtain ⟨hss, hxs0, hxo2⟩ := hspecial
      obtain ⟨z, hzs, hzo, hxz⟩ := h3 x hxs hxo (Or.inr ⟨hxs0, hxo2⟩)
      have hz : z ∉ R := by simp [R, hzs, hzo]
      obtain ⟨w', hw'⟩ := exists_goodWalk_of_reach hz hsR (hT z s)
      obtain ⟨Q, ⟨hQh, hQc, hQR, x', hQl, r', hr', hx'r⟩, hQlen⟩ := exists_short_goodWalk hw'
      rw [← hm] at hQlen
      have hQne : Q ≠ [] := by rintro rfl; simp at hQh
      have hx'R : x' ∉ R := hQR x' (List.mem_of_getLast? hQl)
      have hx'2 : (2 : ℝ) ≤ A x' s + A x' o := by exact_mod_cast stem2 x' hx'R r' hr' hx'r
      have hPQc : (P ++ Q).IsChain fun a b => 0 < A a b := by
        rw [List.isChain_append]
        refine ⟨hPc, hQc, fun a ha b hb => ?_⟩
        rw [hPl] at ha
        rw [hQh] at hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        rw [← ha, ← hb]; exact hxz
      have hPQh : (P ++ Q).head? = some u₀ := by rw [List.head?_append_of_ne_nil _ hPne, hPh]
      have hPQl : (P ++ Q).getLast? = some x' := by simp [List.getLast?_append, hQl]
      have hPQlen : (P ++ Q).length ≤ 2 * m := by simp; omega
      have hPQne : P ≠ P ++ Q := by
        intro h
        have := congrArg List.length h
        simp only [List.length_append] at this
        exact hQne (List.length_eq_zero_iff.mp (by omega))
      set W : Finset (List ι) := {P, P ++ Q}
      have hW : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b := by
        intro w hw; simp only [W, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hPc
        · exact hPQc
      have hWR : ∀ w ∈ W, ∀ y ∈ w, y ∉ R := by
        intro w hw y hy; simp only [W, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hPR y hy
        · rcases List.mem_append.mp hy with hy | hy
          · exact hPR y hy
          · exact hQR y hy
      refine finish W hW hWR ?_
      have hsum := sum_term_le_walkVec (W := W) (A := A) hp hμ0 hu₀ {P, P ++ Q} (by
        intro σ hσ
        simp only [mem_insert, mem_singleton] at hσ
        rcases hσ with rfl | rfl
        · exact ⟨by simp [W], hPne, hPh⟩
        · exact ⟨by simp [W], by simp [hPne], hPQh⟩)
      rw [sum_pair hPQne] at hsum
      have t1 := le_term (A := A) hp hμ.le hPl hPlen
      have t2 := le_term (A := A) hp hμ.le hPQl hPQlen
      rw [hinv, hrootVal, hps, hpo, mul_one] at t1
      rw [hinv2, hrootVal, hps, hpo, mul_one] at t2
      rw [hxs0, hxo2] at t1
      have hx's : (A x' s : ℝ) ≤ A x' s * μ := le_mul_of_one_le_right (Nat.cast_nonneg _) hμ.le
      have he0 : 0 ≤ μ - 1 := by linarith
      have t2' : (μ - 1) * (μ - 1) * 2 ≤ term A R p μ (P ++ Q) := by
        refine le_trans ?_ t2
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 he0)
      have key := le_mulVec_walkVec (A := A) (W := W) (r := s) hp hμ0 hsR hoR hso hu₀
      rw [hps, hpo, hss] at key
      have hso1 : (1 : ℝ) ≤ A s o := by
        have : 1 ≤ A s o := by obtain ⟨k, hk⟩ := h1s; omega
        exact_mod_cast this
      have hwv : 0 ≤ walkVec A R p μ W u₀ := walkVec_nonneg hp hμ0 _
      rw [hps]
      simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, mul_one] at key t1
      nlinarith [mul_le_mul_of_nonneg_right hsu₀' hwv]
    · set W : Finset (List ι) := {P}
      refine finish W (by simpa [W] using hPc) (by simpa [W] using hPR) ?_
      have hwv := hPterm W (by simp [W])
      have key := le_mulVec_walkVec (A := A) (W := W) (r := s) hp hμ0 hsR hoR hso hu₀
      rw [hps, hpo] at key
      have hineq := ineq_caseI (a := A s s) (b := A s o) (c := A x s) (d := A x o)
        (e := μ - 1) (by linarith) he1 (by obtain ⟨k, hk⟩ := h1s; omega) hx2 (by
          intro ha hc
          obtain ⟨k, hk⟩ := h2 x hxs hxo
          have : A x o ≠ 2 := fun h => hspecial ⟨ha, hc, h⟩
          omega)
      have hwv0 : 0 ≤ walkVec A R p μ W u₀ := walkVec_nonneg hp hμ0 _
      rw [hps]
      simp only [add_sub_cancel] at hineq
      nlinarith [mul_le_mul_of_nonneg_right hsu₀' hwv0]
  · -- Case II: `o` has no arc to `s`; weights `p = 1`
    have hos0 : A o s = 0 := by omega
    set p : ι → ℝ := fun _ => 1 with hp_def
    have hp : ∀ t ∈ R, 0 ≤ p t := fun t _ => by simp [p]
    have hRo : ∀ r ∈ R, 0 < A o r → r = o := by
      intro r hr hor
      rcases (hmemR r).mp hr with h | h
      · rw [h] at hor; omega
      · exact h
    have hroots : ∀ y ∉ R, ∀ r ∈ R, 0 < A y r → r = o ∨ r = s :=
      fun y _ r hr _ => ((hmemR r).mp hr).symm
    obtain ⟨u₁, hu₁, hou₁, w₁, hw₁⟩ := exists_goodWalk_from_root hsR hso.symm hRo hroots (hT o s)
    obtain ⟨P₁, ⟨hP₁h, hP₁c, hP₁R, x₁, hP₁l, hx₁s⟩, hP₁len⟩ := exists_short_goodWalk hw₁
    rw [← hm] at hP₁len
    have hP₁ne : P₁ ≠ [] := by rintro rfl; simp at hP₁h
    set W : Finset (List ι) := {P, P₁}
    have hW : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b := by
      intro w hw; simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hPc
      · exact hP₁c
    have hWR : ∀ w ∈ W, ∀ y ∈ w, y ∉ R := by
      intro w hw; simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hPR
      · exact hP₁R
    refine le_perronRoot_of_walks hA hμ0 hp s hsR (by simp [p]) hW hWR ?_
    intro r hr
    have he0 : 0 ≤ μ - 1 := by linarith
    rcases (hmemR r).mp hr with h | h <;> rw [h]
    · have key := le_mulVec_walkVec (A := A) (W := W) (r := s) hp hμ0 hsR hoR hso hu₀
      have t1 := (le_term (A := A) hp hμ.le hPl hPlen).trans
        (term_le_walkVec (W := W) hp hμ0 hu₀ (by simp [W]) hPne hPh)
      rw [hinv, hrootVal] at t1
      have hsu₀' : (1 : ℝ) ≤ A s u₀ := by exact_mod_cast hsu₀
      have hss : (1 : ℝ) ≤ A s s + A s o := by
        have : 1 ≤ A s s + A s o := by obtain ⟨k, hk⟩ := h1s; omega
        exact_mod_cast this
      have hp1 : ∀ t, p t = 1 := fun _ => rfl
      simp only [hp1, mul_one] at key t1 ⊢
      have hwv0 : 0 ≤ walkVec A R (fun _ => (1 : ℝ)) μ W u₀ := walkVec_nonneg hp hμ0 _
      nlinarith [mul_le_mul_of_nonneg_right hsu₀' hwv0, mul_le_mul_of_nonneg_left hx2' he0]
    · have hu₁s : u₁ ≠ s := fun h => hu₁ (h ▸ hsR)
      have key := le_mulVec_walkVec (A := A) (W := W) (r := o) hp hμ0 hsR hoR hso hu₁
      have t1 := (le_term (A := A) hp hμ.le hP₁l hP₁len).trans
        (term_le_walkVec (W := W) hp hμ0 hu₁ (by simp [W]) hP₁ne hP₁h)
      rw [hinv, hrootVal] at t1
      have hou₁' : (1 : ℝ) ≤ A o u₁ := by exact_mod_cast hou₁
      have hoo : (1 : ℝ) ≤ A o o := by
        have : 1 ≤ A o o := by obtain ⟨k, hk⟩ := h1o; omega
        exact_mod_cast this
      have hx₁s' : (1 : ℝ) ≤ A x₁ s := by exact_mod_cast hx₁s
      have hp1 : ∀ t, p t = 1 := fun _ => rfl
      simp only [hp1, mul_one] at key t1 ⊢
      have hwv0 : 0 ≤ walkVec A R (fun _ => (1 : ℝ)) μ W u₁ := walkVec_nonneg hp hμ0 _
      have hx₁o : (0 : ℝ) ≤ A x₁ o := Nat.cast_nonneg _
      have hos0' : (0 : ℝ) ≤ A o s := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hou₁' hwv0, mul_le_mul_of_nonneg_left hx₁s' he0,
        mul_nonneg he0 hx₁o]

/-- **Two-root lower bound.** Let `A` be irreducible with distinct roots `s`, `o` and at least one
other vertex. If each root row has an odd number of root entries, each other row an even number,
and a non-root row whose root entries are two copies of one root has a non-root entry, then
`μ ≤ perronRoot A` where `μ > 1` solves `μ^(card ι - 2) (μ - 1) = 1`. -/
theorem le_perronRoot_two_roots [Nonempty ι]
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) {s o : ι} (hso : s ≠ o)
    (hv : ∃ v, v ≠ s ∧ v ≠ o)
    (h1s : Odd (A s s + A s o)) (h1o : Odd (A o s + A o o))
    (h2 : ∀ x, x ≠ s → x ≠ o → Even (A x s + A x o))
    (h3 : ∀ x, x ≠ s → x ≠ o → (A x s = 2 ∧ A x o = 0 ∨ A x s = 0 ∧ A x o = 2) →
      ∃ z, z ≠ s ∧ z ≠ o ∧ 0 < A x z)
    {μ : ℝ} (hμ : 1 < μ) (hμm : μ ^ (Fintype.card ι - 2) * (μ - 1) = 1) :
    μ ≤ perronRoot A hA := by
  obtain ⟨v, hvs, hvo⟩ := hv
  have hT := (isIrreducible_nat_iff_transGen A).mp hA
  obtain ⟨r, hr, u, hu, hru⟩ := exists_exit (R := {s, o}) (hT s v) (by simp) (by simp [hvs, hvo])
  simp only [mem_insert, mem_singleton, not_or] at hr hu
  rcases hr with h | h
  · rw [h] at hru
    exact le_perronRoot_two_roots_aux hA hso h1s h1o h2 h3 hμ hμm hu.1 hu.2 hru
  · rw [h] at hru
    refine le_perronRoot_two_roots_aux hA hso.symm (by rwa [add_comm]) (by rwa [add_comm])
      (fun x h1 h2' => by rw [add_comm]; exact h2 x h2' h1) (fun x h1 h2' hh => ?_) hμ hμm
      hu.2 hu.1 hru
    obtain ⟨z, a, b, c⟩ := h3 x h2' h1 (by tauto)
    exact ⟨z, b, a, c⟩

end Walks
