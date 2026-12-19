import checks.GaussianAverages

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

lemma keep_measurable (hf : Measurable f) (hg : Measurable g) : MeasurableSet {z | keep f g z} :=
  (show Measurable (fun z : ℝ => ((),z)) by fun_prop)
    (mkeep (mconst hf) (mconst hg))

lemma energy_integrable (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    Integrable (energy a f g) := by
  have he : Measurable (energy a f g) := by
    classical
    exact Measurable.ite (keep_measurable hf.meas hg.meas)
      ((K1_meas.pow_const _).mul ((continuous_abs.measurable.comp
        ((hf.meas.pow_const (1/a)).sub (hg.meas.pow_const (1/a)))).pow_const _)) measurable_const
  exact ((density_budget ha hf hg).mono he
    (ae_of_all _ fun _ => energy_nn _ _ _ _) (ae_of_all _ (energy_le ha hf hg))).int

theorem W_integral (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    Wj a f g = Both.sum f g^(1-a) *
      ∫ z in {z | keep f g z}, K 1 z^a*|f z^(1/a)-g z^(1/a)|^a ∧
    (Both.sum f g = 0 → Wj a f g = 0) := by
  classical
  constructor
  · rw [← integral_indicator (keep_measurable hf.meas hg.meas),Wj]
    rfl
  intro he
  rw [Wj,he,zero_rpow (sub_ne_zero.mpr ha.ne),zero_mul]

end Details

end Manuscript

#print axioms Manuscript.Details.keep_measurable
#print axioms Manuscript.Details.energy_integrable
#print axioms Manuscript.Details.W_integral

