import checks.EndpointAction

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def through (t : ℝ) : Set Mark := Prod.fst ⁻¹' Iic t

lemma through_meas (t) : MeasurableSet (through t) := measurableSet_Iic.preimage measurable_fst

def collected (K : Measure Mark) (F : Mark → ℝ) (t : ℝ) := ∫ p in through t, F p ∂K

lemma right_collected {K : Measure Mark} {u : Mark → ℝ} (hi : Integrable u K) :
    IsRightContinuous (collected K u) := by
  intro t
  have he : collected K u =
      fun s => ∫ p, (through s).indicator u p ∂K := by
    funext s
    exact (integral_indicator (through_meas s)).symm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖u p‖)
    (.of_forall fun s => (hi.indicator (through_meas s)).aestronglyMeasurable)
    (.of_forall fun s => ae_of_all _ fun p => ?_) hi.norm (ae_of_all _ fun p => ?_)
  · exact norm_indicator_le_norm_self _ _
  by_cases hp : p.1 ≤ t
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem (show p ∈ through t from hp),
      indicator_of_mem (show p ∈ through s from hp.trans (le_of_lt hs))]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hp))] with s hs
    rw [indicator_of_notMem (show p ∉ through t from hp),
      indicator_of_notMem (show p ∉ through s from (show s < p.1 from hs).not_ge)]

def net (a : ℝ) (F : World → Mark → ℝ) (w : World) (t : ℝ) :=
  collected (N w) (F w) t - collected (intensity a) (F w) t

lemma net_right (hf : Aware a F) :
    ∀ᵐ w ∂base a, IsRightContinuous (net a F w) := by
  filter_upwards [hf.compensation.1,hf.int.prod_right_ae] with w hw hi t
  exact (right_collected hw t).sub (right_collected hi t)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.through_meas
#print axioms StableHeat.Cut.ShortDip.right_collected
#print axioms StableHeat.Cut.ShortDip.net_right

