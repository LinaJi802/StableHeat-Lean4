import checks.HeatOfCountedPath

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

open Heat
variable {D : Set ℝ} {f : ℝ → ℝ} {e : ℝ × ℝ}


lemma rain_heat_mean (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hf : BB f) :
    (∫ w, SPDE.eval (R.path d μ t w) f ∂P) = SPDE.eval μ (Heat.P t f) := by
  have h := rain_heat_set R ha hd μ le_rfl ht hf MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ,sub_zero] at h
  exact h.trans ((integral_congr_ae ((R.regular ha hd μ).initial.mono fun _ he =>
    congrArg (fun m => SPDE.eval m (Heat.P t f)) he)).trans (by simp))

lemma rain_set_mean (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hD : MeasurableSet D) :
    (∫⁻ w, (R.path d μ t w : Measure ℝ) D ∂P) = Cut.diffuse t μ D := by
  let f : ℝ → ℝ := D.indicator (fun _ => 1)
  have hf : BB f := ⟨measurable_const.indicator hD,1,fun y => by
    by_cases h : y ∈ D <;> simp [f,h]⟩
  have he (m : Measure ℝ) [IsFiniteMeasure m] :
      ENNReal.ofReal (∫ y, f y ∂m) = m D := by
    rw [show f = D.indicator 1 from rfl,integral_indicator_one hD,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← he (Cut.diffuse t μ),Cut.diffuse_dual μ ht hf,← rain_heat_mean R ha hd μ ht hf,
    ofReal_integral_eq_lintegral_ofReal (rain_eval_int R ha hd μ ht hf)
      (ae_of_all _ fun ω => eval_nn _ (fun y => indicator_nonneg (fun _ _ => zero_le_one) _))]
  exact lintegral_congr fun _ => (he _).symm

theorem rain_density_mean (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 < t) (hD : MeasurableSet D) :
    (∫⁻ w, ∫⁻ x in D, ENNReal.ofReal (R.field d μ t w x) ∂volume ∂P) = Cut.diffuse t μ D := by
  rw [← rain_set_mean R ha hd μ ht.le hD]
  apply lintegral_congr_ae
  filter_upwards [R.config_law.quasiMeasurePreserving.ae (Cut.represents_at ha hd μ ht)] with w he
  change _ = (Cut.state a d μ t (R.config w) : Measure ℝ) D
  rw [he,withDensity_apply _ hD]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.rain_heat_mean
#print axioms Manuscript.Details.rain_set_mean
#print axioms Manuscript.Details.rain_density_mean

