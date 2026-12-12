import BestvinaHandel.ValenceTwo
import Preliminaries.PerronFinite

/-!
# The descent argument

Bestvina–Handel prove Theorem 1.7 by descent on the Perron root: among clean representatives of an
irreducible class all of whose vertices have valence at least three, there are only finitely many
Perron roots below any bound (the number of edges is at most `3k` by the Euler bound, and irreducible
nonnegative integer matrices of bounded size have finitely many Perron roots below any bound).
Hence a representative with minimal Perron root exists, and if every non-train-track
representative can be improved, the minimal one is a train track.

## Main results

* `GraphMap.isTrainTrack_of_length_eq_one`: maps sending each edge to a single edge are train
  tracks
* `IsCleanRep.isTrainTrack_of_perron_le_one`: a clean representative with Perron root at most
  one is a train track
* `exists_cleanRep`: a homotopy equivalence of a connected graph has a clean representative
* `IsCleanRep.exists_min`: a clean representative with valences at least three and minimal Perron
  root
* `exists_trainTrack_of_improve`: the descent
-/

namespace TrainTrack

open PathMap

namespace GraphMap

variable {G : Graph}

/-- A graph map sending every edge to a single edge is a train track. -/
theorem isTrainTrack_of_length_eq_one (f : GraphMap G) (h : ∀ e, (f.emap e).length = 1) :
    f.IsTrainTrack := by
  have hl : ∀ a : G.Letter, (f.letterImage a).length = 1 := fun a => by
    unfold letterImage
    split
    · exact h _
    · simp [FreeGroup.invRev, h]
  have key : ∀ k e, ∃ a, f.iterate k e = [a] := by
    intro k e
    induction k with
    | zero => exact ⟨(e, true), rfl⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      rw [iterate_succ, ha]
      exact List.length_eq_one_iff.mp (by simp [mapPath, hl])
  intro k e
  obtain ⟨a, ha⟩ := key k e
  rw [ha]
  exact FreeGroup.IsReduced.singleton

end GraphMap

variable {G₀ : Graph} {φ : PathMap G₀ G₀}

/-- A clean representative of an irreducible class with Perron root at most one is a train track
(its transition matrix is a permutation matrix). -/
theorem IsCleanRep.isTrainTrack_of_perron_le_one (hφ : φ.IsIrreducibleClass) {k : ℕ} {G : Graph}
    {f : GraphMap G} (h : IsCleanRep φ k G f) (h1 : h.perron hφ ≤ 1) : f.IsTrainTrack := by
  have := h.nonempty
  refine f.isTrainTrack_of_length_eq_one fun e => ?_
  rw [← sum_countP_eq_length]
  exact rowSum_eq_one_of_perronRoot_le_one _ (h.irreducible hφ) h1 e

/-- A homotopy equivalence `φ` of a connected graph with `|V| + k = |E|`, `k ≥ 1`, has a clean
representative. -/
theorem exists_cleanRep {k : ℕ} (hk : 1 ≤ k) (hφ : φ.IsHomotopyEquiv) (hG₀ : G₀.Connected)
    (heul : Fintype.card G₀.V + k = Fintype.card G₀.E) :
    ∃ (G : Graph) (f : GraphMap G), IsCleanRep φ k G f := by
  obtain ⟨G, f, -, h, -⟩ := cleanup (φ := φ) k hk _ G₀ φ ∅ rfl hφ (SameOuterClass.refl φ) hG₀
    heul Graph.noCycleIn_empty (by simp [IsInvariantSet])
  exact ⟨G, f, h⟩

/-- Below any bound there are finitely many Perron roots of clean representatives all of whose
vertices have valence at least three. -/
theorem finite_perron (hφ : φ.IsIrreducibleClass) (k : ℕ) (K : ℝ) :
    {r : ℝ | ∃ (G : Graph) (f : GraphMap G) (h : IsCleanRep φ k G f),
      (∀ v, 3 ≤ G.valence v) ∧ h.perron hφ = r ∧ r ≤ K}.Finite := by
  refine ((Set.finite_Icc 1 (3 * k)).biUnion fun m hm => finite_perronRoots_card m hm.1 K).subset ?_
  rintro r ⟨G, f, h, hval, rfl, hK⟩
  have := h.nonempty
  refine Set.mem_biUnion (x := Fintype.card G.E)
    ⟨Fintype.card_pos, Graph.card_E_le_of_valence h.euler hval⟩ ?_
  exact ⟨G.E, inferInstance, inferInstance, h.nonempty, f.transitionMatrix, h.irreducible hφ, rfl,
    rfl, hK⟩

/-- A clean representative with all valences at least three and minimal Perron root. -/
theorem IsCleanRep.exists_min (hφ : φ.IsIrreducibleClass) (k : ℕ)
    (h₀ : ∃ (G : Graph) (f : GraphMap G) (_ : IsCleanRep φ k G f), ∀ v, 3 ≤ G.valence v) :
    ∃ (G : Graph) (f : GraphMap G) (h : IsCleanRep φ k G f), (∀ v, 3 ≤ G.valence v) ∧
      ∀ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'), (∀ v, 3 ≤ G'.valence v) →
        h.perron hφ ≤ h'.perron hφ := by
  obtain ⟨G₁, f₁, h₁, hval₁⟩ := h₀
  obtain ⟨r, ⟨G, f, h, hval, rfl, hK⟩, hmin⟩ :=
    Set.exists_min_image _ id (finite_perron hφ k (h₁.perron hφ))
      ⟨_, G₁, f₁, h₁, hval₁, rfl, le_rfl⟩
  refine ⟨G, f, h, hval, fun G' f' h' hval' => ?_⟩
  by_cases hle : h'.perron hφ ≤ h₁.perron hφ
  · exact hmin _ ⟨G', f', h', hval', rfl, hle⟩
  · exact hK.trans (not_le.mp hle).le

/-- **The descent.** If every clean representative with all valences at least three and Perron root
greater than one that is not a train track can be improved to a clean representative with smaller
Perron root, then some clean representative with all valences at least three is a train track. -/
theorem exists_trainTrack_of_improve (hφ : φ.IsIrreducibleClass) {k : ℕ} (hk : 1 ≤ k)
    (h₀ : ∃ (G : Graph) (f : GraphMap G), IsCleanRep φ k G f)
    (himp : ∀ (G : Graph) (f : GraphMap G) (h : IsCleanRep φ k G f), (∀ v, 3 ≤ G.valence v) →
      1 < h.perron hφ → ¬ f.IsTrainTrack →
        ∃ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'), h'.perron hφ < h.perron hφ) :
    ∃ (G : Graph) (f : GraphMap G) (_ : IsCleanRep φ k G f), (∀ v, 3 ≤ G.valence v) ∧
      f.IsTrainTrack := by
  obtain ⟨G₁, f₁, h₁⟩ := h₀
  obtain ⟨G₂, f₂, h₂, hval₂, -⟩ := reduceValenceTwo hφ k hk _ G₁ f₁ h₁ rfl
  obtain ⟨G, f, h, hval, hmin⟩ := IsCleanRep.exists_min hφ k ⟨G₂, f₂, h₂, hval₂⟩
  refine ⟨G, f, h, hval, ?_⟩
  by_contra htt
  by_cases h1 : h.perron hφ ≤ 1
  · exact htt (h.isTrainTrack_of_perron_le_one hφ h1)
  obtain ⟨G', f', h', hlt⟩ := himp G f h hval (not_le.mp h1) htt
  obtain ⟨G'', f'', h'', hval'', hle''⟩ := reduceValenceTwo hφ k hk _ G' f' h' rfl
  exact absurd (hmin G'' f'' h'' hval'') (not_le.mpr (hle''.trans_lt hlt))

end TrainTrack
