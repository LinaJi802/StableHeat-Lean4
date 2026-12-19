import checks.RightCharge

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

lemma collected_sub {K : Measure Mark} {u : Mark → ℝ} (hi : Integrable u K) (h : s ≤ t) :
    (∫ p, if p.1 ∈ Ioc s t then u p else 0 ∂K) = collected K u t - collected K u s := by
  rw [collected,collected,← integral_indicator (through_meas t),
    ← integral_indicator (through_meas s),← integral_sub (hi.indicator (through_meas t))
      (hi.indicator (through_meas s))]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hs : p.1 ≤ s
  · rw [ite_eq_right (show p.1 ∉ Ioc s t from fun h => h.1.not_ge hs),
      indicator_of_mem (show p ∈ through t from hs.trans h),
      indicator_of_mem (show p ∈ through s from hs),sub_self]
  rw [indicator_of_notMem (show p ∉ through s from hs),sub_zero]
  by_cases ht : p.1 ≤ t
  · rw [ite_eq_left (show p.1 ∈ Ioc s t from ⟨lt_of_not_ge hs,ht⟩),
      indicator_of_mem (show p ∈ through t from ht)]
  rw [ite_eq_right (show p.1 ∉ Ioc s t from fun h => ht h.2),
    indicator_of_notMem (show p ∉ through t from ht)]

lemma during_net (hf : Aware a F) (h : ∀ w, τ w ≤ σ w) :
    centered a (during τ σ F) =ᵐ[base a] fun w => net a F w (σ w) - net a F w (τ w) := by
  filter_upwards [hf.compensation.1,hf.int.prod_right_ae] with w hw hi
  rw [centered,sumN,Cloud.price,net,net]
  unfold during
  change Integrable (F w) (intensity a) at hi
  rw [collected_sub hw (h w),collected_sub hi (h w)]
  ring

lemma wage_net (ht : t ≤ 1) (a d μ ν c w) :
    net a (wage a d μ ν 1 c) w t = centered a (wage a d μ ν t c) w := by
  have he : (through t).indicator (wage a d μ ν 1 c w) = wage a d μ ν t c w := by
    funext p
    by_cases hpt : p.1 ≤ t
    · rw [indicator_of_mem (show p ∈ through t from hpt)]
      simp [wage,income,reward,mem_Ioc,hpt,hpt.trans ht]
    · rw [indicator_of_notMem (show p ∉ through t from hpt)]
      simp [wage,income,reward,mem_Ioc,hpt]
  rw [net,collected,collected,← integral_indicator (through_meas t),
    ← integral_indicator (through_meas t),he]
  rfl

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.collected_sub
#print axioms StableHeat.Cut.ShortDip.during_net
#print axioms StableHeat.Cut.ShortDip.wage_net

