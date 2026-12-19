import StableHeat.Statement.Gain
import StableHeat.Screen.Grid

/-! The dyadic screening sum in (v:mscreen), including its index shift. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ η : FiniteMeasure ℝ} {X Y : Process Ω} {u v : SpaceDensity Ω}
  {T : ℝ≥0}


def scaleMass (a x : ℝ) (η : State) (j : ℕ) :=
  Mix.grid j ^ (-p a) *
    ∫ y, exp (-(y-x)^2 / (64*Mix.grid j)) ∂(η : Measure ℝ)

def screenSum (a L x : ℝ) (η : State) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (1 - exp (-(L * scaleMass a x η (j+1))))

theorem ledger_eq (a L x : ℝ) (n : ℕ) (η : State) :
    Mix.ledger a L x n η = screenSum a L x η n := by
  apply Finset.sum_congr rfl
  intro j _
  unfold Mix.bill Mix.Z Mix.obs eval Mix.center Mix.test scaleMass
  rw [← integral_const_mul,← integral_const_mul]
  congr 3
  apply integral_congr_ae
  filter_upwards with y
  have he : -(1/64:ℝ) * ((y-x)/√(Mix.grid (j+1)))^2 =
      -(y-x)^2 / (64*Mix.grid (j+1)) := by
    rw [div_pow,Real.sq_sqrt (Mix.grid_pos _).le]
    ring
  rw [he]
  ring

end StableHeat.Statement
