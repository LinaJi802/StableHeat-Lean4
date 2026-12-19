import checks.ClippedMaximal
import checks.StoppedFatou

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

theorem square_maximal (hm : Measurable X) (hn : ∀ w, 0 ≤ X w)
    (hi : MemLp Y 2 P) (h : CrossBound P X Y) :
    Budget P (fun w => X w ^ 2) (4 * ∫ w, Y w ^ 2 ∂P) := by
  refine Growth.Sampling.fatou_cap
    (fun n => clipped_maximal hm hn hi h (Nat.cast_nonneg n))
    (hm.pow_const 2).aemeasurable (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards with w
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (X w))] with n he
  rw [clipPeak,min_eq_right he]

theorem doob_square (hi : IntegralOn N F T I) (hT : 0 ≤ T) (hm : Known ℱ F)
    (hf : MemLp (uncurry (segmentField F 0 T)) 2 (P.prod (StableHeat.intensity a))) :
    Budget P (fun w => peak I T w ^ 2)
      (4 * ∫ q, squareField (segmentField F 0 T) q ∂P.prod (StableHeat.intensity a)) := by
  obtain ⟨he,heq⟩ := integral_on_isometry hi hT hm hf
  rw [← heq]
  exact square_maximal ((hi.peak_measurable hT).mono (ℱ.le _) le_rfl) (peak_nonneg I T)
    he (fun _ hv => peak_tail hi hT (cost_of_square (hm.segment _ _) hf) hv)

theorem bounded_square_maximal (hi : IntegralOn N F T I) (hT : 0 ≤ T) (hm : Known ℱ F)
    (hf : Budget (P.prod (StableHeat.intensity a)) (squareField (segmentField F 0 T)) C) :
    Budget P (fun w => peak I T w ^ 2) (4*C) :=
  (doob_square hi hT hm
    ((memLp_two_iff_integrable_sq (hm.segment _ _).meas.aestronglyMeasurable).mpr hf.int)).bigger
    (mul_le_mul_of_nonneg_left hf.le (by norm_num))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.square_maximal
#print axioms Manuscript.Mesh.doob_square
#print axioms Manuscript.Mesh.bounded_square_maximal

