import Preliminaries.TrainTrack

/-!
# Train track transition matrices

`IsTrainTrackTransition G M`: `M` is the transition matrix of an irreducible expanding train track
map of `G`. Its Perron root is the stretch factor of that map, so statements about stretch factors
of train track maps can be phrased over these matrices.

## Main definitions

* `IsTrainTrackTransition G M`

## Main results

* `IsTrainTrackTransition.irreducible`, `IsTrainTrackTransition.expanding`
* `GraphMap.isTrainTrackTransition`: the transition matrix of an irreducible expanding train track
  map is a train track transition matrix
-/

namespace TrainTrack

/-- `M` is a train track transition matrix on `G`: the transition matrix of an irreducible expanding
train track map of `G`. -/
def IsTrainTrackTransition (G : Graph) [Nonempty G.E] (M : Matrix G.E G.E ℕ) : Prop :=
  ∃ f : GraphMap G, f.IsIrreducibleTrainTrack ∧ f.transitionMatrix = M

namespace IsTrainTrackTransition

variable {G : Graph} [Nonempty G.E] {M : Matrix G.E G.E ℕ}

theorem irreducible (hM : IsTrainTrackTransition G M) :
    (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  obtain ⟨f, hf, rfl⟩ := hM
  exact hf.irreducible

theorem expanding (hM : IsTrainTrackTransition G M) : 1 < perronRoot M hM.irreducible := by
  obtain ⟨f, hf, rfl⟩ := hM
  exact hf.expanding

end IsTrainTrackTransition

/-- The transition matrix of an irreducible expanding train track map is a train track transition
matrix; its Perron root is the stretch factor of the map. -/
theorem GraphMap.isTrainTrackTransition {G : Graph} [Nonempty G.E] (f : GraphMap G)
    (hf : f.IsIrreducibleTrainTrack) : IsTrainTrackTransition G f.transitionMatrix :=
  ⟨f, hf, rfl⟩

end TrainTrack
