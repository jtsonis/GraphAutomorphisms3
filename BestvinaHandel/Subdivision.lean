import BestvinaHandel.Marking

/-!
# Subdivision (Bestvina–Handel, Lemma 1.10)

Subdividing an edge `e` of `G` at an interior point that `f` sends to a vertex. Combinatorially:
`f(e) = α · β` with `α, β` nonempty, and `e` is cut into `e' = some e` (from `ι e` to a new vertex
`none`) and `e'' = none` (from the new vertex to `τ e`), with `f(e') = α` and `f(e'') = β`; every
occurrence of `e` in an edge image is replaced by `e' e''`.

## Main definitions

* `Graph.subdivide G e`, the letter substitution `Subdivision.subLetter` and its extension
  `Subdivision.subPath`
* `Subdivision.subdivideMap e`, `Subdivision.collapseMap e`: the subdivision and its homotopy
  inverse
* `GraphMap.SubdivisionPoint f e`: a splitting `f(e) = α β` (built from any splitting by
  `SubdivisionPoint.ofSplit`)
* `GraphMap.subdivide f p`: the subdivided topological representative

## Main results

* `Graph.valence_subdivide_some`, `Graph.valence_subdivide_none`: valences
* `Subdivision.isReduced_subPath`, `Subdivision.isHomotopyEquiv_subdivideMap`
* `GraphMap.subdivide_sameOuterClass`: the subdivided map represents the same outer class
* `GraphMap.subdivide_isHomotopyEquiv`
* `GraphMap.subdivide_irreducible`, `GraphMap.subdivide_perronRoot`: irreducibility and the
  Perron root are preserved (Lemma 1.10)
-/

namespace TrainTrack

namespace Graph

/-- `G` with the edge `e` cut in two: vertices `Option G.V` (the new vertex is `none`), edges
`Option G.E`, where `some e` runs from `ι e` to `none` and `none` runs from `none` to `τ e`. -/
abbrev subdivide (G : Graph) (e : G.E) : Graph where
  V := Option G.V
  E := Option G.E
  src x := match x with
    | some x => some (G.src x)
    | none => none
  tgt x := match x with
    | some x => if x = e then none else some (G.tgt x)
    | none => some (G.tgt e)

lemma card_filter_eq_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ x, if P x then 1 else 0 :=
  Finset.card_filter P _

/-- Old vertices keep their valence. -/
lemma valence_subdivide_some (G : Graph) (e : G.E) (v : G.V) :
    (G.subdivide e).valence (some v) = G.valence v := by
  unfold valence
  simp only [card_filter_eq_sum, Fintype.sum_option]
  have h1 : ∀ x : G.E, ((G.subdivide e).src (some x) = some v) = (G.src x = v) := by
    intro x; simp
  have h2 : (G.subdivide e).src none = some v ↔ False := by simp
  simp only [h1, h2, ite_false, zero_add]
  congr 1
  have h3 : ∀ x : G.E, ((G.subdivide e).tgt (some x) = some v ↔ x ≠ e ∧ G.tgt x = v) := by
    intro x; by_cases hx : x = e <;> simp [hx]
  have h4 : ((G.subdivide e).tgt none = some v ↔ G.tgt e = v) := by simp
  simp only [h3, h4]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add, add_left_cancel_iff]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [Finset.ne_of_mem_erase hx]

/-- The new vertex has valence two. -/
lemma valence_subdivide_none (G : Graph) (e : G.E) : (G.subdivide e).valence none = 2 := by
  unfold valence
  simp only [card_filter_eq_sum, Fintype.sum_option]
  have h1 : ∀ x : G.E, ((G.subdivide e).src (some x) = none) ↔ False := by intro x; simp
  have h2 : ∀ x : G.E, ((G.subdivide e).tgt (some x) = none) ↔ x = e := by
    intro x; by_cases hx : x = e <;> simp [hx]
  simp only [h1, h2, ite_false, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end Graph

namespace Subdivision

variable {G : Graph} (e : G.E)

/-- The image of an oriented edge of `G` in `G.subdivide e`. -/
def subLetter (a : G.Letter) : List (G.subdivide e).Letter :=
  if a.1 = e then (if a.2 then [(some e, true), (none, true)] else [(none, false), (some e, false)])
  else [(some a.1, a.2)]

/-- The image of an edge path of `G` in `G.subdivide e`. -/
def subPath (l : List G.Letter) : List (G.subdivide e).Letter := l.flatMap (subLetter e)

variable {e}

lemma subPath_nil : subPath e [] = [] := rfl

lemma subPath_cons (a : G.Letter) (l : List G.Letter) :
    subPath e (a :: l) = subLetter e a ++ subPath e l := by
  simp [subPath]

lemma subPath_append (l₁ l₂ : List G.Letter) :
    subPath e (l₁ ++ l₂) = subPath e l₁ ++ subPath e l₂ := by
  simp [subPath]

lemma subLetter_ne_nil (a : G.Letter) : subLetter e a ≠ [] := by
  unfold subLetter; split_ifs <;> simp

lemma subPath_ne_nil {l : List G.Letter} (h : l ≠ []) : subPath e l ≠ [] := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [subPath_cons]
  exact fun h' => subLetter_ne_nil a (List.append_eq_nil_iff.mp h').1

lemma isPath_subLetter (a : G.Letter) :
    (G.subdivide e).IsPath (some (G.start a)) (some (G.finish a)) (subLetter e a) := by
  rcases a with ⟨x, b⟩
  unfold subLetter
  by_cases hx : x = e
  · subst hx
    cases b <;> simp [Graph.start, Graph.finish, Graph.subdivide]
  · cases b <;> simp [hx, Graph.start, Graph.finish, Graph.subdivide]

lemma isPath_subPath {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    (G.subdivide e).IsPath (some u) (some w) (subPath e l) := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at h; subst h; exact rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    subst h1
    rw [subPath_cons]
    exact Graph.isPath_append.mpr ⟨_, isPath_subLetter a, ih h2⟩

lemma isChain_subLetter (a : G.Letter) :
    (subLetter e a).IsChain fun x y => x.1 = y.1 → x.2 = y.2 := by
  unfold subLetter; split_ifs <;> simp

lemma head_subLetter (a : G.Letter) :
    (subLetter e a).head? = some ((if a.1 = e then (if a.2 then (some e, true) else (none, false))
      else (some a.1, a.2)) : (G.subdivide e).Letter) := by
  unfold subLetter; split_ifs <;> rfl

lemma getLast_subLetter (a : G.Letter) :
    (subLetter e a).getLast? = some ((if a.1 = e then (if a.2 then (none, true) else (some e, false))
      else (some a.1, a.2)) : (G.subdivide e).Letter) := by
  unfold subLetter; split_ifs <;> rfl

lemma head_subPath_cons (a : G.Letter) (l : List G.Letter) :
    (subPath e (a :: l)).head? = (subLetter e a).head? := by
  rw [subPath_cons, List.head?_append]
  obtain ⟨x, hx⟩ : ∃ x, (subLetter e a).head? = some x := by
    rw [head_subLetter]; exact ⟨_, rfl⟩
  rw [hx]; rfl

/-- Subdivision preserves reduced paths. -/
lemma isReduced_subPath {l : List G.Letter} (h : FreeGroup.IsReduced l) :
    FreeGroup.IsReduced (subPath e l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a l ih =>
    rw [FreeGroup.IsReduced, subPath_cons, List.isChain_append]
    refine ⟨isChain_subLetter a, ih (h.tail), ?_⟩
    intro x hx y hy
    cases l with
    | nil => simp [subPath_nil] at hy
    | cons b l =>
      rw [head_subPath_cons, head_subLetter] at hy
      rw [getLast_subLetter] at hx
      have hab : a.1 = b.1 → a.2 = b.2 := (FreeGroup.isReduced_cons_cons.mp h).1
      rw [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      simp only at hab
      by_cases ha : a1 = e <;> by_cases hb : b1 = e
      · subst ha; subst hb; cases a2 <;> cases b2 <;> simp_all
      · subst ha; cases a2 <;> simp_all [Ne.symm hb]
      · subst hb; cases b2 <;> simp_all
      · simp_all

lemma subLetter_flip (a : G.Letter) :
    subLetter e (a.1, !a.2) = FreeGroup.invRev (subLetter e a) := by
  rcases a with ⟨x, b⟩
  unfold subLetter
  by_cases hx : x = e <;> cases b <;> simp [hx, FreeGroup.invRev]

/-! ## The change of marking -/

/-- The subdivision `G → G.subdivide e`. -/
def subdivideMap (e : G.E) : PathMap G (G.subdivide e) where
  vmap := some
  emap x := subLetter e (x, true)
  isPath x := by simpa [Graph.start, Graph.finish] using isPath_subLetter (e := e) (x, true)

lemma subdivideMap_letterImage (a : G.Letter) :
    (subdivideMap e).letterImage a = subLetter e a := by
  rcases a with ⟨x, b⟩
  cases b
  · simpa [PathMap.letterImage, subdivideMap] using (subLetter_flip (e := e) (x, true)).symm
  · rfl

lemma subdivideMap_mapPath (l : List G.Letter) : (subdivideMap e).mapPath l = subPath e l := by
  unfold PathMap.mapPath subPath
  congr 1
  funext a
  exact subdivideMap_letterImage a

/-- The homotopy inverse of the subdivision: collapse `some e` to the vertex `ι e`. -/
def collapseMap (e : G.E) : PathMap (G.subdivide e) G where
  vmap v := v.getD (G.src e)
  emap x := match x with
    | some x => if x = e then [] else [(x, true)]
    | none => [(e, true)]
  isPath x := by
    rcases x with _ | x
    · simp [Graph.start, Graph.finish]
    · by_cases hx : x = e
      · subst hx; simp
      · simp [hx, Graph.start, Graph.finish]

lemma homotopic_collapse_subdivide :
    PathMap.Homotopic ((collapseMap e).comp (subdivideMap e)) (PathMap.id G) := by
  refine PathMap.homotopic_of_mk_eq (fun _ => rfl) fun x => ?_
  congr 1
  change (collapseMap e).mapPath (subLetter e (x, true)) = [(x, true)]
  unfold subLetter
  by_cases hx : x = e
  · subst hx; simp [PathMap.mapPath, PathMap.letterImage, collapseMap]
  · simp [hx, PathMap.mapPath, PathMap.letterImage, collapseMap]

lemma homotopic_subdivide_collapse :
    PathMap.Homotopic ((subdivideMap e).comp (collapseMap e)) (PathMap.id (G.subdivide e)) := by
  refine ⟨fun v => match v with | some _ => [] | none => [(some e, true)], ?_, ?_⟩
  · intro v
    rcases v with _ | v
    · simp [subdivideMap, collapseMap, Graph.start, Graph.finish]
    · simp [subdivideMap, collapseMap]
  · intro x
    rcases x with _ | x
    · change FreeGroup.mk ((subdivideMap e).mapPath [(e, true)]) * FreeGroup.mk [] =
        FreeGroup.mk [(some e, true)] * FreeGroup.mk [(none, true)]
      rw [subdivideMap_mapPath, FreeGroup.mul_mk, FreeGroup.mul_mk]
      simp [subPath, subLetter]
    · by_cases hx : x = e
      · subst hx
        simp [PathMap.comp, collapseMap, PathMap.id, PathMap.mapPath_nil]
      · simp [PathMap.comp, collapseMap, PathMap.id, hx, subdivideMap_mapPath, subPath, subLetter]

theorem isHomotopyEquiv_subdivideMap : (subdivideMap e).IsHomotopyEquiv :=
  ⟨collapseMap e, homotopic_collapse_subdivide, homotopic_subdivide_collapse⟩

/-! ## Counting letters -/

/-- The edge of `G` underlying an edge of `G.subdivide e`. -/
def proj (e : G.E) (j : Option G.E) : G.E := j.getD e

lemma countP_subLetter (a : G.Letter) (j : Option G.E) :
    (subLetter e a).countP (fun b => b.1 = j) = if a.1 = proj e j then 1 else 0 := by
  rcases a with ⟨x, b⟩
  unfold subLetter
  by_cases hx : x = e
  · subst hx
    rcases j with _ | y
    · cases b <;> simp [proj]
    · by_cases hy : y = x
      · subst hy; cases b <;> simp [proj]
      · cases b <;> simp [proj, Ne.symm hy]
  · rcases j with _ | y
    · simp [proj, hx]
    · by_cases hy : x = y
      · subst hy; simp [proj, hx]
      · simp [proj, hx, hy]

/-- The number of occurrences of `j` in a subdivided path is the number of occurrences of the
underlying edge `proj e j` in the original path. -/
lemma countP_subPath (w : List G.Letter) (j : Option G.E) :
    (subPath e w).countP (fun b => b.1 = j) = w.countP (fun a => a.1 = proj e j) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [subPath_cons, List.countP_append, ih, countP_subLetter, List.countP_cons]
    simp only [decide_eq_true_eq]
    omega

/-- Weighted letter count: `∑ⱼ #{a ∈ w | a.1 = π j} h j = ∑_{a ∈ w} ∑_{π j = a.1} h j`. -/
lemma sum_countP_mul {E ι : Type*} [Fintype ι] [DecidableEq E] (π : ι → E) (h : ι → ℝ)
    (w : List (E × Bool)) :
    ∑ j, ((w.countP fun a => a.1 = π j : ℕ) : ℝ) * h j =
      (w.map fun a => ∑ j, if π j = a.1 then h j else 0).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, ih]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : π j = a.1
    · simp [hj]
    · simp [hj, Ne.symm hj]

end Subdivision

/-! ## The subdivided map -/

namespace GraphMap

open Subdivision

variable {G : Graph}

/-- A point in the interior of `e` that `f` sends to a vertex `w`: a splitting `f(e) = α β` of the
edge image into two nonempty paths through `w`. -/
structure SubdivisionPoint (f : GraphMap G) (e : G.E) where
  α : List G.Letter
  β : List G.Letter
  w : G.V
  split : f.emap e = α ++ β
  isPath_α : G.IsPath (f.vmap (G.src e)) w α
  isPath_β : G.IsPath w (f.vmap (G.tgt e)) β
  α_ne_nil : α ≠ []
  β_ne_nil : β ≠ []

namespace SubdivisionPoint

variable {f : GraphMap G} {e : G.E} (p : f.SubdivisionPoint e)

lemma isReduced_α : FreeGroup.IsReduced p.α := by
  have h := f.isReduced e
  rw [p.split, FreeGroup.IsReduced, List.isChain_append] at h
  exact h.1

lemma isReduced_β : FreeGroup.IsReduced p.β := by
  have h := f.isReduced e
  rw [p.split, FreeGroup.IsReduced, List.isChain_append] at h
  exact h.2.1

/-- The path of `G` underlying the image of an edge of `G.subdivide e`. -/
def word : Option G.E → List G.Letter
  | some x => if x = e then p.α else f.emap x
  | none => p.β

lemma word_ne_nil (j : Option G.E) : p.word j ≠ [] := by
  rcases j with _ | x
  · exact p.β_ne_nil
  · by_cases hx : x = e
    · simpa [word, hx] using p.α_ne_nil
    · simpa [word, hx] using f.ne_nil x

lemma isReduced_word (j : Option G.E) : FreeGroup.IsReduced (p.word j) := by
  rcases j with _ | x
  · exact p.isReduced_β
  · by_cases hx : x = e
    · simpa [word, hx] using p.isReduced_α
    · simpa [word, hx] using f.isReduced x

/-- The words of the two halves of `e` make up `f(e)`. -/
lemma word_some_append_word_none : p.word (some e) ++ p.word none = f.emap e := by
  simp [word, p.split]

/-- Any splitting of `f(e)` into two nonempty paths is a subdivision point. -/
noncomputable def ofSplit {α β : List G.Letter} (h : f.emap e = α ++ β) (hα : α ≠ [])
    (hβ : β ≠ []) : f.SubdivisionPoint e :=
  have hp := Graph.isPath_append.mp (h ▸ f.isPath e)
  { α := α, β := β, w := hp.choose, split := h, isPath_α := hp.choose_spec.1,
    isPath_β := hp.choose_spec.2, α_ne_nil := hα, β_ne_nil := hβ }

end SubdivisionPoint

variable (f : GraphMap G) {e : G.E} (p : f.SubdivisionPoint e)

/-- **Subdivision** (Bestvina–Handel, Lemma 1.10): the map of `G.subdivide e` induced by `f`, sending
the new vertex to `w`, `e' = some e` over `α` and `e'' = none` over `β`. -/
def subdivide : GraphMap (G.subdivide e) where
  vmap v := some (v.elim p.w f.vmap)
  emap j := subPath e (p.word j)
  isPath j := by
    rcases j with _ | x
    · exact isPath_subPath p.isPath_β
    · by_cases hx : x = e
      · subst hx
        simpa [SubdivisionPoint.word] using isPath_subPath (e := x) p.isPath_α
      · simpa [SubdivisionPoint.word, hx] using isPath_subPath (e := e) (f.isPath x)
  ne_nil j := subPath_ne_nil (p.word_ne_nil j)
  isReduced j := isReduced_subPath (p.isReduced_word j)

lemma subdivide_emap (j : Option G.E) : (f.subdivide p).emap j = subPath e (p.word j) := rfl

lemma subdivide_transitionMatrix (i j : Option G.E) :
    (f.subdivide p).transitionMatrix i j = (p.word i).countP (fun a => a.1 = proj e j) :=
  countP_subPath _ _

/-- The subdivision intertwines `f` and `f.subdivide p` (on the nose, up to reduction). -/
theorem homotopic_subdivide :
    PathMap.Homotopic ((subdivideMap e).comp f.toPathMap) ((f.subdivide p).toPathMap.comp (subdivideMap e)) := by
  refine PathMap.homotopic_of_mk_eq (fun _ => rfl) fun x => congrArg FreeGroup.mk ?_
  change (subdivideMap e).mapPath (f.emap x) = (f.subdivide p).toPathMap.mapPath (subLetter e (x, true))
  rw [subdivideMap_mapPath]
  unfold subLetter
  by_cases hx : x = e
  · subst hx
    simp only [ite_true]
    rw [← p.word_some_append_word_none, subPath_append]
    simp [PathMap.mapPath, PathMap.letterImage, GraphMap.toPathMap, subdivide_emap]
  · simp [hx, PathMap.mapPath, PathMap.letterImage, GraphMap.toPathMap, subdivide_emap,
      SubdivisionPoint.word]

/-- Subdivision does not change the outer class. -/
theorem subdivide_sameOuterClass :
    PathMap.SameOuterClass f.toPathMap (f.subdivide p).toPathMap :=
  ⟨subdivideMap e, isHomotopyEquiv_subdivideMap, f.homotopic_subdivide p⟩

theorem subdivide_isHomotopyEquiv (hf : f.IsHomotopyEquiv) : (f.subdivide p).IsHomotopyEquiv :=
  ((f.subdivide p).graphToPathHomotopyEquiv).mpr
    ((f.subdivide_sameOuterClass p).isHomotopyEquiv ((f.graphToPathHomotopyEquiv).mp hf))

/-- Subdivision preserves irreducibility of the transition matrix. -/
theorem subdivide_irreducible (hM : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ((f.subdivide p).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen] at hM ⊢
  -- a letter of `word i` gives arrows from `i` to all of its lifts
  have hlift : ∀ i (a : G.Letter), a ∈ p.word i → ∀ j, proj e j = a.1 →
      0 < (f.subdivide p).transitionMatrix i j := by
    intro i a ha j hj
    rw [subdivide_transitionMatrix]
    exact List.countP_pos_iff.mpr ⟨a, ha, by simp [hj]⟩
  -- an arrow `x → y` of `G` comes from some lift of `x`
  have hstep : ∀ x y, 0 < f.transitionMatrix x y →
      ∃ i, proj e i = x ∧ ∃ a ∈ p.word i, a.1 = y := by
    intro x y hxy
    obtain ⟨a, ha, hay⟩ := List.countP_pos_iff.mp hxy
    simp only [decide_eq_true_eq] at hay
    by_cases hx : x = e
    · subst hx
      rw [← p.word_some_append_word_none, List.mem_append] at ha
      rcases ha with ha | ha
      · exact ⟨some x, rfl, a, ha, hay⟩
      · exact ⟨none, rfl, a, ha, hay⟩
    · exact ⟨some x, rfl, a, by simpa [SubdivisionPoint.word, hx] using ha, hay⟩
  intro i j
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (p.word_ne_nil i)
  -- `i` reaches every lift of every edge reachable from `a.1`
  have key : ∀ y, Relation.ReflTransGen (fun a b => 0 < f.transitionMatrix a b) a.1 y →
      ∀ j, proj e j = y → Relation.TransGen (fun a b => 0 < (f.subdivide p).transitionMatrix a b) i j := by
    intro y hy
    induction hy with
    | refl => exact fun j hj => Relation.TransGen.single (hlift i a ha j hj)
    | tail _ hxy ih =>
      obtain ⟨i', hi', a', ha', hay⟩ := hstep _ _ hxy
      exact fun j hj => (ih i' hi').tail (hlift i' a' ha' j (hj.trans hay.symm))
  exact key _ (hM a.1 (proj e j)).to_reflTransGen j rfl

/-- Subdivision preserves the Perron root (Bestvina–Handel, Lemma 1.10). -/
theorem subdivide_perronRoot [Nonempty G.E] (hM : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hM₁ : ((f.subdivide p).transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (f.subdivide p).transitionMatrix hM₁ = perronRoot f.transitionMatrix hM := by
  obtain ⟨v, -, hr, hv, -, hMv, -⟩ := perronRoot_spec f.transitionMatrix hM
  set r := perronRoot f.transitionMatrix hM
  -- the `v`-length of a path
  set L : List G.Letter → ℝ := fun w => (w.map fun a => v a.1).sum with hLdef
  have hcount : ∀ w : List G.Letter,
      ∑ y, ((w.countP fun a => a.1 = y : ℕ) : ℝ) * v y = L w := by
    intro w
    rw [sum_countP_mul (fun y : G.E => y) v w]
    simp [hLdef]
  have hL : ∀ x, L (f.emap x) = r * v x := by
    intro x
    have := congrFun hMv x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← hcount, ← this]
    rfl
  -- the eigenvector of the subdivided matrix
  set v₁ : Option G.E → ℝ := fun i => L (p.word i) / r with hv₁
  have hLapp : ∀ l₁ l₂, L (l₁ ++ l₂) = L l₁ + L l₂ := by simp [hLdef]
  have hfib : ∀ y, ∑ j, (if proj e j = y then v₁ j else 0) = v y := by
    intro y
    rw [Fintype.sum_option, Finset.sum_eq_single y
      (fun x _ hx => ite_eq_right (by simpa [proj] using hx)) (by simp)]
    simp only [proj, Option.getD_none, Option.getD_some, ite_true]
    by_cases hy : y = e
    · subst hy
      simp only [ite_true, hv₁, SubdivisionPoint.word]
      rw [← add_div, add_comm, ← hLapp, ← p.split, hL]
      field_simp
    · simp only [Ne.symm hy, ite_false, zero_add, hv₁, SubdivisionPoint.word]
      rw [ite_eq_right hy, hL]
      field_simp
  have hL_nonneg : ∀ w, 0 ≤ L w := fun w =>
    List.sum_nonneg fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact (hv a.1).le
  symm
  refine perronRoot_unique _ hM₁ v₁ r (fun i => div_nonneg (hL_nonneg _) hr.le) ?_ ?_
  · intro h0
    have h := congrFun h0 (some e)
    simp only [hv₁, Pi.zero_apply, div_eq_zero_iff, hr.ne', or_false] at h
    have hpos : 0 < L (p.word (some e)) := by
      apply List.sum_pos
      · intro x hx
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        exact hv a.1
      · simpa using p.word_ne_nil (some e)
    exact hpos.ne' h
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    simp only [subdivide_transitionMatrix]
    rw [sum_countP_mul (proj e) v₁ (p.word i)]
    simp only [hfib]
    simp only [hv₁]
    field_simp
    rfl

end GraphMap

end TrainTrack
