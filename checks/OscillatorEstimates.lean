import checks.OscillatorRepresentative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma flat_square {z : Space} (hf : ⇑(U z) =ᵐ[volume] f) :
    (∫ t, f t ^ 2) = ‖z‖ ^ 2 := by
  simp_rw [sq]
  rw [← flat_scalar hf hf,real_inner_self_eq_norm_sq,U.norm_map,sq]

lemma flat_budget {z : Space} (hf : ⇑(U z) =ᵐ[volume] f) :
    Budget volume (fun t => f t ^ 2) (‖z‖ ^ 2) := by
  have h := (Lp.memLp _).ae_eq hf
  exact ⟨ae_of_all _ fun _ => sq_nonneg _,
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h,(flat_square hf).le⟩

theorem sample_moment (p : graph) :
    Budget volume (fun t => (t * sample p t)^2) (4 * ‖p‖^2) := by
  apply ((flat_moment p).bigger (show 2 * ‖value p‖^2 + 4 * ‖slope p‖^2 ≤ 4 * ‖p‖^2 from
    by rw [pair_norm]; linarith only [sq_nonneg ‖value p‖])).transfer
  filter_upwards [sample_ae p] with t ht
  rw [ht]

theorem sample_square (p : graph) : Budget volume (fun t => sample p t ^ 2) (‖p‖ ^ 2) := by
  refine (flat_budget (sample_ae p)).bigger ?_
  rw [pair_norm]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sample_energy (p : graph) : Budget volume (fun t => speed p t ^ 2) (4 * ‖p‖ ^ 2) := by
  have h := ((flat_budget (U_ae (slope p))).scale (show (0:ℝ) ≤ 2 by norm_num)).add
    ((flat_moment p).scale (show (0:ℝ) ≤ 1/2 by norm_num))
  have hs : Measurable (speed p) :=
    (gauge_meas (Lp.stronglyMeasurable _).measurable).sub
      ((measurable_id'.div_const 2).mul (gauge_meas (Lp.stronglyMeasurable _).measurable))
  refine (h.bigger ?_).mono (hs.pow_const 2) (ae_of_all _ fun _ => sq_nonneg _) ?_
  · rw [pair_norm]
    linarith only [sq_nonneg ‖value p‖]
  filter_upwards [U_ae (value p)] with t ht
  rw [ht,speed,flatDerivative]
  linarith only [sq_nonneg (gauge (slope p) t + t/2 * gauge (value p) t)]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.flat_square
#print axioms Manuscript.Sobolev.flat_budget
#print axioms Manuscript.Sobolev.sample_moment
#print axioms Manuscript.Sobolev.sample_square
#print axioms Manuscript.Sobolev.sample_energy

