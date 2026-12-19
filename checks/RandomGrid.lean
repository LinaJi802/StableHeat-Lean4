import checks.GridDistance

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable [IsProbabilityMeasure P]

def sampleField (R : Rain a P ℱ) (μ : SPDE.State) (T d : ℝ) (w : Ω) : Lone T :=
  pack T (Joint.panel (R.field d μ) w)

lemma sampleField_meas (R : Rain a P ℱ) (μ T d) : Measurable (sampleField R μ T d) :=
  pack_meas T (Joint.mpanel (R.field_pred d μ))

lemma sample_mass (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    Budget P (fun w => ‖sampleField R μ T d w‖) (T * mass μ) := by
  have h := R.regular ha hd μ
  refine Budget.of_cap (sampleField_meas R μ T d).norm (ae_of_all _ fun _ => norm_nonneg _)
    (mul_nonneg hT (mass_nn _)) ?_
  have hi := field_occupation P T h.predictable
  rw [Manuscript.Details.power_after_stopping R ha hd,lintegral_prod _
    (show Measurable (fun p : Ω × ℝ × ℝ => ENNReal.ofReal (Joint.panel (R.field d μ) p.1 p.2))
      from (Joint.mpanel h.predictable).ennreal_ofReal).aemeasurable] at hi
  rw [ENNReal.ofReal_mul hT,mul_comm,← hi]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [h.finite T] with w hw
  rw [sampleField,packed_mass hw]
  exact lintegral_congr fun z => congrArg _ (abs_of_nonneg (h.nonneg z.1 w z.2))

theorem sample_approx (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d > 0, ∀ r, ‖r‖ ≤ step l →
      Budget P (fun w => dist (operator T l r (sampleField R μ T d w))
        (sampleField R μ T d w)) ε := by
  filter_upwards [uniform_grid R ha hT μ hε] with l hl d hd r hr
  have hm := sampleField_meas R μ T d
  refine Budget.of_cap (((operator T l r).continuous.dist continuous_id').measurable.comp hm)
    (ae_of_all _ fun _ => dist_nonneg) hε.le (le_trans (le_of_eq ?_) (hl d hd r hr))
  exact lintegral_congr_ae (((R.regular ha hd μ).finite T).mono fun _ hw => packed_error hw l r)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.sampleField_meas
#print axioms Manuscript.Mesh.sample_mass
#print axioms Manuscript.Mesh.sample_approx

