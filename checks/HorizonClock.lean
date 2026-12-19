import checks.HorizonDensity

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {I : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Horizon
variable (H : Horizon N μ η X Y u v m₀ T)
local notation "Q₀" => bias P X Y m₀ T
local notation "Mₜ" => capital X Y

abbrev scaled (ℱ : Filtration ℝ m) (hT : 0 ≤ T) : Filtration ℝ m :=
  ⟨fun s => ℱ (s*T),fun _ _ h => ℱ.mono (mul_le_mul_of_nonneg_right h hT),fun _ => ℱ.le _⟩

abbrev run (X : Path Ω) (T : ℝ) : Path Ω := fun s => X (s*T)

include H

lemma rescaled : Backed P (scaled ℱ H.term) Q₀ (fun r => Mₜ (r*T)) m₀ :=
  ⟨H.pos,fun _ h => H.cap_read (H.rescale h).1,fun _ h => H.nn (H.rescale h),
    fun _ h => H.cap_int (H.rescale h),fun _ h => H.mean (H.rescale h),
    fun _ h _ hm => H.event (H.rescale h) hm,H.right⟩

lemma pair : HeatPair P (scaled ℱ H.term) Q₀ (run X T) (run Y T) m₀ := by
  have ho : ∀ᵐ w ∂P, ∀ r ∈ Icc (0:ℝ) 1,
      (run Y T r w : Measure ℝ) ≤ (run X T r w : Measure ℝ) :=
    H.order.mono fun _ h r hr => h _ (H.rescale hr)
  exact ⟨H.rescaled,ho,(withDensity_absolutelyContinuous _ _).ae_le ho,
    fun _ ht => H.high.adapted _ (H.rescale ht).1,
    fun _ ht => H.low.adapted _ (H.rescale ht).1⟩

lemma uniform_positive :
    ∀ᵐ w ∂Q₀, ∃ δ > 0, ∀ r ∈ Icc (0:ℝ) T, δ ≤ Mₜ r w := by
  let _ := H.prob
  filter_upwards [H.rescaled.uniform_positive] with w hw
  obtain ⟨δ,hδ,h⟩ := hw
  refine ⟨δ,hδ,fun r hr => ?_⟩
  have hi := h _ (time_ratio hr).1
  rwa [(time_ratio hr).2] at hi

lemma probabilities :
    ∀ᵐ w ∂Q₀, ∀ r ∈ Icc (0:ℝ) T, IsProbabilityMeasure (excessLaw (X r w) (Y r w)) := by
  have ho : ∀ᵐ w ∂Q₀, ∀ r ∈ Icc (0:ℝ) T, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le H.order
  filter_upwards [ho,H.uniform_positive] with w h ⟨δ,hδ,h'⟩ r hr
  exact excessLaw_prob (h r hr) (hδ.trans_le (h' r hr))

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Horizon.rescaled
#print axioms StableHeat.Growth.Horizon.pair
#print axioms StableHeat.Growth.Horizon.uniform_positive
#print axioms StableHeat.Growth.Horizon.probabilities

