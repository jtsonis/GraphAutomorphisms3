import BestvinaHandel.Existence

/-!
# Legal turns from a potential

A *potential* for a graph map `f` is a function `π` on oriented edges together with an injective
`σ` such that `π (Df d) = σ (π d)` for every direction `d`: the direction map `Df` acts on `π` by the
fixed shift `σ`. Since `σ` is injective, two directions with different potentials never have the
same image under any iterate of `Df`. So a turn whose two directions have different potentials is
legal (`GraphMap.legal_of_potential`), and a map whose edge images only cross such turns is a train
track (`GraphMap.isTrainTrack_of_potential`).

Typical potentials are a `Df`-invariant colouring (`σ = id`) or a phase in `ZMod k` / `Fin k` that
`Df` advances by one.
-/

namespace TrainTrack

namespace GraphMap

variable {G : Graph} {f : GraphMap G} {α : Type*}

lemma potential_iterate {π : G.Letter → α} {σ : α → α} (hπ : ∀ d, π (f.Df d) = σ (π d))
    (m : ℕ) (d : G.Letter) : π (f.Df^[m] d) = σ^[m] (π d) := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hπ]

/-- A turn whose two directions have different potentials is legal. -/
lemma legal_of_potential (π : G.Letter → α) (σ : α → α) (hσ : Function.Injective σ)
    (hπ : ∀ d, π (f.Df d) = σ (π d)) {x y : G.Letter} (h : π (x.1, !x.2) ≠ π y) :
    f.Legal x y := by
  intro m hm
  have := congrArg π hm
  rw [potential_iterate hπ, potential_iterate hπ] at this
  exact h (hσ.iterate m this)

/-- A map whose edge images only cross turns with different potentials is a train track. -/
theorem isTrainTrack_of_potential (π : G.Letter → α) (σ : α → α) (hσ : Function.Injective σ)
    (hπ : ∀ d, π (f.Df d) = σ (π d))
    (h : ∀ e, (f.emap e).IsChain fun x y => π (x.1, !x.2) ≠ π y) : f.IsTrainTrack :=
  isTrainTrack_of_legal fun e => (h e).imp fun _ _ => legal_of_potential π σ hσ hπ

end GraphMap

end TrainTrack
