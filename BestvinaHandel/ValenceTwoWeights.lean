import BestvinaHandel.ValenceTwo
import PerronFrobenius.Collapse

open Matrix

/-!
# Valence-two vertices of train track maps

Let `v` be a valence-two vertex whose two edge ends lie on distinct edges `a` and `b`
(`Graph.IsValenceTwoAt`; every valence-two vertex of a connected graph of positive rank is of this
kind, `Graph.exists_isValenceTwoAt`). A reduced path enters `v` along one of `a`, `b` and leaves
along the other, so it crosses `a` and `b` equally often up to two. For a train track map every
`fᵏ(e)` is reduced, so the columns `a`, `b` of every power `Mᵏ` of the transition matrix differ by
at most two, and the left Perron eigenvector gives `a` and `b` the same weight. Consequently the
valence-two homotopy that collapses `b` into `a` (Bestvina–Handel, Lemma 1.13) keeps the stretch
factor as an eigenvalue, with a positive left eigenvector, before any tightening.

## Main definitions

* `Graph.IsValenceTwoAt G v a b`, `Graph.crossDiff`

## Main results

* `GraphMap.transitionMatrix_pow_apply`: `(Mᵏ) e e'` counts the `e'`-letters of `fᵏ(e)`
* `Graph.IsValenceTwoAt.abs_crossDiff_le_two`: valence-two balance of reduced paths
* `GraphMap.transitionMatrix_pow_balanced`
* `GraphMap.IsIrreducibleTrainTrack.weights_eq`: equal Perron weights at a valence-two vertex
* `GraphMap.IsIrreducibleTrainTrack.collapse_left_eigen`,
  `GraphMap.IsIrreducibleTrainTrack.perronRoot_collapse`: the collapse keeps the stretch factor
-/

namespace TrainTrack

open PathMap

namespace GraphMap

variable {G : Graph}

lemma sum_map_eq_sum_countP {E : Type*} [Fintype E] [DecidableEq E] (l : List (E × Bool))
    (h : E → ℕ) : (l.map fun a => h a.1).sum = ∑ x, l.countP (fun a => a.1 = x) * h x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, decide_eq_true_eq, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring

/-- The entries of `Mᵏ` count letters of `fᵏ(e)`. -/
lemma transitionMatrix_pow_apply (f : GraphMap G) (k : ℕ) (e e' : G.E) :
    (f.transitionMatrix ^ k) e e' = (f.iterate k e).countP (fun a => a.1 = e') := by
  induction k generalizing e' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, GraphMap.iterate, Function.iterate_zero, _root_.id,
      List.countP_cons, List.countP_nil, decide_eq_true_eq]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, GraphMap.iterate_succ, ← GraphMap.toPathMap_mapPath,
      PathMap.countP_mapPath]
    have := sum_map_eq_sum_countP (f.iterate k e) (fun x => f.transitionMatrix x e')
    exact (Finset.sum_congr rfl fun x _ => by rw [ih]).trans this.symm

/-- `fᵏ(e)` is a path from `fᵏ(ι e)` to `fᵏ(τ e)`. -/
lemma isPath_iterate (f : GraphMap G) (k : ℕ) (e : G.E) :
    G.IsPath (f.vmap^[k] (G.src e)) (f.vmap^[k] (G.tgt e)) (f.iterate k e) := by
  induction k with
  | zero => simp [GraphMap.iterate, Graph.start, Graph.finish]
  | succ k ih =>
    rw [GraphMap.iterate_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact f.isPath_mapPath ih

end GraphMap

namespace Graph

variable {G : Graph}

/-- `v` is a valence-two vertex whose two edge ends lie on the distinct edges `a` and `b`: both
touch `v`, neither is a loop at `v`, and no other edge touches `v`. -/
structure IsValenceTwoAt (G : Graph) (v : G.V) (a b : G.E) : Prop where
  ne : a ≠ b
  touch_a : G.src a = v ∨ G.tgt a = v
  touch_b : G.src b = v ∨ G.tgt b = v
  not_loop_a : ¬(G.src a = v ∧ G.tgt a = v)
  not_loop_b : ¬(G.src b = v ∧ G.tgt b = v)
  no_other : ∀ x : G.E, (G.src x = v ∨ G.tgt x = v) → x = a ∨ x = b

lemma touch_letter_iff {v : G.V} (x : G.Letter) :
    (G.start x = v ∨ G.finish x = v) ↔ (G.src x.1 = v ∨ G.tgt x.1 = v) := by
  rcases x with ⟨e, s⟩; cases s <;> simp [Graph.start, Graph.finish, or_comm]

lemma both_letter_iff {v : G.V} (x : G.Letter) :
    (G.start x = v ∧ G.finish x = v) ↔ (G.src x.1 = v ∧ G.tgt x.1 = v) := by
  rcases x with ⟨e, s⟩; cases s <;> simp [Graph.start, Graph.finish, and_comm]

/-- At a valence-two vertex of a connected graph of positive rank, the two edge ends lie on
distinct edges (`exists_of_valence_eq_two`). -/
lemma exists_isValenceTwoAt (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    (heul : Fintype.card G.V + k = Fintype.card G.E) {v : G.V} (hv : G.valence v = 2) :
    ∃ a b, G.IsValenceTwoAt v a b := by
  obtain ⟨d₁, d₂, hne, hf₁, hf₂, hs₁, hs₂, hother⟩ := exists_of_valence_eq_two hG hk heul hv
  have t₁ := (touch_letter_iff (v := v) d₁).mp (Or.inr hf₁)
  have t₂ := (touch_letter_iff (v := v) d₂).mp (Or.inr hf₂)
  refine ⟨d₁.1, d₂.1, hne, t₁, t₂, fun h => hs₁ ?_, fun h => hs₂ ?_, fun x hx => ?_⟩
  · exact ((both_letter_iff d₁).mpr h).1
  · exact ((both_letter_iff d₂).mpr h).1
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hother x hc.1 hc.2
    rcases hx with hx | hx
    · exact h1 hx
    · exact h2 hx

namespace IsValenceTwoAt

variable {v : G.V} {a b : G.E} (h : G.IsValenceTwoAt v a b)
include h

lemma edge_of_touch {x : G.Letter} (hx : G.start x = v ∨ G.finish x = v) : x.1 = a ∨ x.1 = b :=
  h.no_other x.1 ((touch_letter_iff x).mp hx)

lemma touch_of_edge {x : G.Letter} (hx : x.1 = a ∨ x.1 = b) : G.start x = v ∨ G.finish x = v := by
  rw [touch_letter_iff]
  rcases hx with hx | hx <;> rw [hx]
  exacts [h.touch_a, h.touch_b]

lemma not_both {x : G.Letter} (hx : x.1 = a ∨ x.1 = b) : ¬(G.start x = v ∧ G.finish x = v) := by
  rw [both_letter_iff]
  rcases hx with hx | hx <;> rw [hx]
  exacts [h.not_loop_a, h.not_loop_b]

end IsValenceTwoAt

/-- The number of `a`-letters minus the number of `b`-letters of an edge path. -/
def crossDiff (a b : G.E) (l : List G.Letter) : ℤ :=
  (l.countP (fun x => x.1 = a) : ℤ) - l.countP (fun x => x.1 = b)

lemma crossDiff_cons (a b : G.E) (x : G.Letter) (l : List G.Letter) :
    crossDiff a b (x :: l) =
      crossDiff a b l + ((if x.1 = a then 1 else 0) - (if x.1 = b then 1 else 0)) := by
  simp only [crossDiff, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> push_cast <;> ring

namespace IsValenceTwoAt

variable {v : G.V} {a b : G.E} (h : G.IsValenceTwoAt v a b)
include h

/-- A reduced path that does not start at `v` crosses `a` and `b` equally often, up to one: each
passage through `v` crosses one of them on the way in and the other on the way out. -/
lemma abs_crossDiff_le_one : ∀ (N : ℕ) (l : List G.Letter) (u w : G.V), l.length ≤ N →
    G.IsPath u w l → FreeGroup.IsReduced l → u ≠ v → |crossDiff a b l| ≤ 1
  | _, [], _, _, _, _, _, _ => by simp [crossDiff]
  | 0, _ :: _, _, _, hl, _, _, _ => by simp at hl
  | N + 1, x :: l, u, w, hl, hp, hr, hu => by
    obtain ⟨hs, hp'⟩ := hp
    have hsx : G.start x ≠ v := hs ▸ hu
    by_cases hx : x.1 = a ∨ x.1 = b
    · have hfx : G.finish x = v := (h.touch_of_edge hx).resolve_left hsx
      cases l with
      | nil =>
        rw [crossDiff_cons]
        rcases hx with hx | hx
        · simp [hx, h.ne, crossDiff]
        · simp [hx, h.ne.symm, crossDiff]
      | cons y l' =>
        obtain ⟨hsy, hp2⟩ := hp'
        rw [hfx] at hsy
        have hy := h.edge_of_touch (Or.inl hsy)
        have hfy : G.finish y ≠ v := fun hf => h.not_both hy ⟨hsy, hf⟩
        have hxy : x.1 ≠ y.1 := by
          intro he
          have h2 : x.2 = y.2 := List.rel_of_isChain_cons_cons hr he
          have : x = y := Prod.ext he h2
          subst this
          exact h.not_both hx ⟨hsy, hfx⟩
        have ih := abs_crossDiff_le_one N l' _ w (by simp at hl; omega) hp2 hr.tail.tail hfy
        rw [crossDiff_cons, crossDiff_cons]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · simp [hx, hy, h.ne, h.ne.symm]; exact ih
        · simp [hx, hy, h.ne, h.ne.symm]; exact ih
        · exact absurd (hx.trans hy.symm) hxy
    · push Not at hx
      have hfx : G.finish x ≠ v := fun hf => by
        rcases h.edge_of_touch (Or.inr hf) with h' | h'
        exacts [hx.1 h', hx.2 h']
      have ih := abs_crossDiff_le_one N l _ w (by simp at hl; omega) hp' hr.tail hfx
      rw [crossDiff_cons]
      simp [hx.1, hx.2]; exact ih

/-- **Valence-two balance.** A reduced path crosses the two edges at a valence-two vertex equally
often, up to two. -/
lemma abs_crossDiff_le_two {u w : G.V} {l : List G.Letter} (hp : G.IsPath u w l)
    (hr : FreeGroup.IsReduced l) : |crossDiff a b l| ≤ 2 := by
  by_cases hu : u = v
  · cases l with
    | nil => simp [crossDiff]
    | cons x l =>
      obtain ⟨hs, hp'⟩ := hp
      have hx := h.edge_of_touch (Or.inl (hs.trans hu))
      have hfx : G.finish x ≠ v := fun hf => h.not_both hx ⟨hs.trans hu, hf⟩
      have ih := h.abs_crossDiff_le_one _ l _ w le_rfl hp' hr.tail hfx
      rw [crossDiff_cons]
      rw [abs_le] at ih ⊢
      rcases hx with hx | hx
      · simp [hx, h.ne]; constructor <;> linarith [ih.1, ih.2]
      · simp [hx, h.ne.symm]; constructor <;> linarith [ih.1, ih.2]
  · exact (h.abs_crossDiff_le_one _ l u w le_rfl hp hr hu).trans (by norm_num)

end IsValenceTwoAt

end Graph

namespace GraphMap

variable {G : Graph} {v : G.V} {a b : G.E}

/-- For a train track map, the columns `a` and `b` of every power of the transition matrix differ
by at most `2` in every row: the edge paths `fᵏ(e)` are reduced. -/
theorem transitionMatrix_pow_balanced (f : GraphMap G) (hf : f.IsTrainTrack)
    (h : G.IsValenceTwoAt v a b) (k : ℕ) (i : G.E) :
    (f.transitionMatrix ^ k) i a ≤ (f.transitionMatrix ^ k) i b + 2 ∧
      (f.transitionMatrix ^ k) i b ≤ (f.transitionMatrix ^ k) i a + 2 := by
  rw [transitionMatrix_pow_apply, transitionMatrix_pow_apply]
  have := h.abs_crossDiff_le_two (isPath_iterate f k i) (hf k i)
  rw [Graph.crossDiff, abs_le] at this
  omega

variable [Nonempty G.E]

/-- **Equal weights at a valence-two vertex.** For an irreducible expanding train track map, every
left eigenvector for the stretch factor (in particular the left Perron eigenvector) gives the two
edges at a valence-two vertex the same weight. -/
theorem IsIrreducibleTrainTrack.weights_eq {f : GraphMap G} (hf : f.IsIrreducibleTrainTrack)
    (h : G.IsValenceTwoAt v a b) {w : G.E → ℝ}
    (hw : ∀ j, ∑ i, w i * f.transitionMatrix i j = f.stretchFactor hf * w j) : w a = w b :=
  left_eigen_eq_of_bounded_diff _ hf.expanding hw 2 (transitionMatrix_pow_balanced f hf.trainTrack h)

/-- **Valence-two collapse of a train track.** Collapsing `b` into `a` at a valence-two vertex
(adding the row of `b` to that of `a` and dropping the column `b`) keeps the stretch factor as an
eigenvalue, with the restricted left Perron eigenvector, which is positive. -/
theorem IsIrreducibleTrainTrack.collapse_left_eigen {f : GraphMap G}
    (hf : f.IsIrreducibleTrainTrack) (h : G.IsValenceTwoAt v a b) :
    ∃ w : G.E → ℝ, (∀ i, 0 < w i) ∧ ∀ y : {i // i ≠ b},
      ∑ x : {i // i ≠ b}, w x * collapseMatrix f.transitionMatrix a b x y =
        f.stretchFactor hf * w y := by
  obtain ⟨-, w, -, -, hwpos, -, hMw, -⟩ := perronRoot_spec f.transitionMatrix hf.irreducible
  have hcol : ∀ j, ∑ i, w i * f.transitionMatrix i j = f.stretchFactor hf * w j := fun j => by
    have := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [stretchFactor, ← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨w, hwpos, collapseMatrix_left_eigen _ h.ne hcol (hf.weights_eq h hcol)⟩

/-- If the collapsed matrix is irreducible, its Perron root is the stretch factor. -/
theorem IsIrreducibleTrainTrack.perronRoot_collapse {f : GraphMap G}
    (hf : f.IsIrreducibleTrainTrack) (h : G.IsValenceTwoAt v a b) [Nonempty {i // i ≠ b}]
    (hC : ((collapseMatrix f.transitionMatrix a b).map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (collapseMatrix f.transitionMatrix a b) hC = f.stretchFactor hf := by
  obtain ⟨w, hwpos, hw⟩ := hf.collapse_left_eigen h
  refine perronRoot_eq_of_left_eigen _ hC (fun x => w x) _ (fun x => (hwpos x).le)
    (fun h0 => ?_) hw
  have := congrFun h0 ⟨a, h.ne⟩
  simp at this
  exact (hwpos a).ne' this

end GraphMap

end TrainTrack
