import checks.StrongRestart
import StableHeat.Restart.Parameters
import StableHeat.HalfLine.Filtration

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


/-- Sample a new mass after the specified nonnegative length. -/
def futureMass (a d : ℝ) (z : (State × ℝ) × World) :=
  mass (state a d z.1.1 (max z.1.2 0) z.2)

lemma futureMass_meas (a d) : Measurable (futureMass a d) :=
  mass_meas.comp (mstate_of _ _ measurable_fst.fst
    (measurable_fst.snd.max measurable_const) measurable_snd)

lemma futureMass_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (z : State × ℝ) :
    (∫ w, futureMass a d (z,w) ∂base a) = mass z.1 := by
  simp only [futureMass]
  rw [Cut.mass_mean ha hd z.1 (le_max_right z.2 (0:ℝ))]

lemma time_known_le (hτ : IsStoppingTime (flow a) τ) (ht : ∀ w, τ w ≤ t)
    (a' : ∀ w, ↑(0:ℝ) ≤ τ w) :
    Measurable[hτ.measurableSpace] (fun w => t - (τ w).untopD 0) ∧
    ∀ w, 0 ≤ (τ w).untopD 0 ∧ (τ w).untopD 0 ≤ t := by
  let _ := hτ.measurableSpace
  exact ⟨measurable_const.sub (hτ.measurable.untopD 0),
    fun w => ⟨untop_nonneg (a' w),(coe_time_le (ht w)).2⟩⟩

/-- The restart law gives optional sampling of the total mass without
    a uniform bound on the overshoot of a mass level. -/
lemma sample_mass (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w)
    (ht : ∀ w, τ w ≤ t) (ht₀ : 0 ≤ t) (hA : MeasurableSet[hτ.measurableSpace] A) :
    IntegrableOn (fun w => mass (resumeState a d μ τ w)) A (base a) ∧
    (∫ w in A, mass (resumeState a d μ τ w) ∂base a) =
      ∫ w in A, mass (state a d μ t w) ∂base a := by
  let X := fun w => (resumeState a d μ τ w,t-(τ w).untopD 0)
  let W := fun w => (X w,resumeNoise a τ w)
  have hb (w) (_ : w ∈ A) : ↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤ :=
    ⟨h₀ w,ne_top_of_le_ne_top WithTop.coe_ne_top (ht w)⟩
  obtain ⟨hm,hi⟩ := time_known_le hτ ht h₀
  have hj : Measurable[hτ.measurableSpace] X := (resumeState_meas hτ d μ).prodMk hm
  have hx := hj.mono hτ.measurableSpace_le le_rfl
  have hw : MeasurePreserving W ((base a).restrict A)
      ((((base a).restrict A).map X).prod (base a)) := resume_joint hτ hA hb hj
  have he : futureMass a d ∘ W =ᵐ[(base a).restrict A] (fun w => mass (state a d μ t w)) := by
    filter_upwards [(strong_restart ha hd μ hτ hA hb).2.2] with w h
    change mass (state a d (resumeState a d μ τ w) (max (t-(τ w).untopD 0) 0)
      (resumeNoise a τ w)) = _
    rw [max_eq_left (sub_nonneg.mpr (hi w).2),← h.2.1 _ (sub_nonneg.mpr (hi w).2),add_sub_cancel]
  have hg := (futureMass_meas a d).aestronglyMeasurable
    (μ := (((base a).restrict A).map X).prod (base a))
  have hu := (hw.integrable_comp hg).mp
    ((mass_moment ha hd μ ht₀).int.integrableOn.congr he.symm)
  have hm' : Measurable (fun z : State × ℝ => mass z.1) := mass_meas.comp measurable_fst
  constructor
  · have hl := hu.integral_prod_left
    simp_rw [futureMass_integral ha hd] at hl
    exact (integrable_map_measure hm'.aestronglyMeasurable hx.aemeasurable).mp hl
  have hv := integral_map (μ := (base a).restrict A) hw.measurable.aemeasurable (futureMass_meas a d).aestronglyMeasurable
  rw [hw.map_eq, integral_prod _ hu] at hv
  rw [← integral_congr_ae he]
  change _ = ∫ w in A, futureMass a d (W w) ∂base a
  rw [← hv]
  simp_rw [futureMass_integral ha hd]
  exact (integral_map hx.aemeasurable hm'.aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.futureMass_meas
#print axioms Manuscript.Details.futureMass_integral
#print axioms Manuscript.Details.time_known_le
#print axioms Manuscript.Details.sample_mass

