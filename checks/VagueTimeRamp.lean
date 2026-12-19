import checks.FutureLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {E : Type*} [TopologicalSpace E] {Y : E → Measure StableHeat.Mark}
  {ν : Measure StableHeat.Mark} {s : ℝ} {f : TestFamily positiveSize} {x : E}

lemma FiniteInside.test_integrable (h : FiniteInside positiveSize ν)
    (f : TestFamily positiveSize) : Integrable f.val ν := by
  have ht := h _ f.property.2.1 f.property.2.2
  obtain ⟨C, hC⟩ := f.property.2.1.exists_bound_of_continuous f.property.1
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((integrableOn_const (C := C) ht.ne).mono' f.property.1.measurable.aestronglyMeasurable
      (ae_of_all _ hC))
    (fun _ hp => not_ne_iff.mp fun h' => hp (subset_tsupport _ h'))

def timeRamp (s b : ℝ) (n : ℕ) (p : StableHeat.Mark) :=
  min 1 (max 0 ((n:ℝ) * (p.1 - s) + b))

lemma timeRamp_range (s b : ℝ) (n : ℕ) (p : StableHeat.Mark) : timeRamp s b n p ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

def timeWeight (f : TestFamily positiveSize) (s b : ℝ) (n : ℕ) : TestFamily positiveSize :=
  ⟨fun p => timeRamp s b n p * f.val p,
    (show Continuous (timeRamp s b n) by unfold timeRamp; fun_prop).mul f.property.1,
    HasCompactSupport.mul_left (f := timeRamp s b n) f.property.2.1,
    tsupport_mul_subset_right.trans f.property.2.2⟩

lemma timeRamp_limit (s b : ℝ) (p : StableHeat.Mark) (hp : p.1 ≠ s) :
    ∀ᶠ n in atTop, timeRamp s b n p = (after s).indicator (fun _ => (1:ℝ)) p := by
  rcases hp.lt_or_gt with h|h
  · rw [indicator_of_notMem (show p ∉ after s from h.not_gt)]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (b / (s-p.1)))] with n hn
    have he := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    rw [timeRamp,max_eq_left (by linarith),min_eq_right zero_le_one]
  · rw [indicator_of_mem (show p ∈ after s from h)]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((1-b) / (p.1-s)))] with n hn
    have he := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    rw [timeRamp,min_eq_left (le_max_of_le_right (by linarith))]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FiniteInside.test_integrable
#print axioms Manuscript.Mesh.timeRamp_range
#print axioms Manuscript.Mesh.timeRamp_limit

