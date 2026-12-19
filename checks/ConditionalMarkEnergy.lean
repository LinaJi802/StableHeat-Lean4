import checks.FutureOccupation
import checks.MaskedSegment
import checks.WindowMarkSquare

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma future_square (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hs : 0 ≤ s) (ht : s ≤ t) (he : MeasurableSet[ℱ s] E) :
    (∫ w in E, ∫ p, segmentField (bare R d μ) s t w p ^ 2 ∂StableHeat.intensity a ∂P) =
      Cut.err a d * (t-s) * ∫ w in E, wealth R d μ s w ∂P := by
  have hnn : 0 ≤ ∫ w in E, wealth R d μ s w ∂P := integral_nonneg fun _ => mass_nn _
  have hv : MemLp (uncurry (segmentField (bare R d μ) s t)) 2 (P.prod (StableHeat.intensity a)) :=
    segment_square (bare_known R d μ) hs (bare_square R ha hd μ (hs.trans ht))
  rw [integral_eq_lintegral_of_nonneg_ae (μ := P.restrict E)
    (f := fun w => ∫ p, segmentField (bare R d μ) s t w p ^ 2 ∂StableHeat.intensity a)
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hv.integrable_sq.integral_prod_left.integrableOn.aestronglyMeasurable)]
  have hh : (∫⁻ w in E, ENNReal.ofReal (∫ p, segmentField (bare R d μ) s t w p ^ 2
      ∂StableHeat.intensity a) ∂P) =
      ENNReal.ofReal (Cut.err a d) * ENNReal.ofReal (∫ w in E, wealth R d μ s w ∂P) *
        ENNReal.ofReal (t-s) := by
    rw [mul_assoc,← field_future_mass R ha hd μ hs t he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hv.integrable_sq.prod_right_ae] with w hw
    change Integrable (fun p => segmentField (bare R d μ) s t w p ^ 2) (StableHeat.intensity a) at hw
    rw [ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun _ => sq_nonneg _)]
    exact bare_mark_square R ha hd μ hs t w
  rw [hh,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Cut.err_pos ha hd).le,
    ENNReal.toReal_ofReal hnn,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.future_square

