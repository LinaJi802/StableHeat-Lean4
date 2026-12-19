import checks.ConditionalSupport

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {Q : Measure Record} {A : Set Record} {f : Mark → ℝ}

abbrev stage (Q : Measure Record) := augment Q history.rightCont

namespace Law
variable [IsProbabilityMeasure Q] (h : Law a Q)
include h

lemma read_mean (hs : 0 ≤ s) (hf : Slab a s t f) (hA : MeasurableSet[history.rightCont s] A)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ R in A, g (raw marks f R) ∂Q) =
      Q.real A * ∫ w, g (raw Cloud.N f w) ∂Cloud.base a := by
  have hn := (later_meas s).comp mmarks
  have he := (indep_law (history.rightCont s) hn).mp (h.rat.free hs) A hA
  rw [← Measure.map_map (μ := Q) (later_meas s) mmarks,h.shared,Counting.shared,
    Measure.map_map (later_meas _) cloud_meas] at he
  have hi := congrArg (fun ν : Measure (Measure Mark) => ∫ μ, g (read f μ) ∂ν) he
  have hm : Measurable (fun μ => g (read f μ)) := hg.comp (mread hf.meas)
  simp only [integral_smul_measure,integral_map hn.aemeasurable hm.aestronglyMeasurable,
    integral_map ((later_meas s).comp cloud_meas).aemeasurable hm.aestronglyMeasurable,
    comp_apply,read_later hf,smul_eq_mul] at hi
  exact hi

lemma integrable (hf : Slab a s t f) : ∀ᵐ R ∂Q, Integrable f (marks R) := by
  rw [← ae_map_iff mmarks.aemeasurable (p := fun ν => Integrable f ν)
      (measurable_integrable hf.meas),h.shared,Counting.shared,
    ae_map_iff cloud_meas.aemeasurable (measurable_integrable hf.meas)]
  exact (Cloud.raw_int _ hf.meas hf.integrable).1

def source : Raw a Q history.rightCont where
  N := marks
  support := h.support
  adapted := fun hs _ hf => (adapted_raw hs hf).mono (history.le_rightCont _) le_rfl
  finite := fun _ _ hf => h.integrable hf
  mean := fun hs _ hf A hA => (h.read_mean hs hf hA measurable_id').trans
    (congrArg (Q.real A * ·) (Cloud.raw_int _ hf.meas hf.integrable).2.2)
  law := by
    intro s t f hs _ hf A hA
    have he := Cloud.law_slab hf MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
    rw [setIntegral_univ,probReal_univ,one_mul] at he
    exact (h.read_mean hs hf hA (g := fun x => exp (-x)) (by fun_prop)).trans
      (congrArg (Q.real A * ·) he)

def noise : Noise a Q.completion (stage Q) := h.source.noise

lemma noise_read (R : Aug Q) : h.noise.N R = marks (forget Q R) := rfl
end Law

end StableHeat.Restart

#print axioms StableHeat.Restart.Law.read_mean
#print axioms StableHeat.Restart.Law.source
#print axioms StableHeat.Restart.Law.noise
#print axioms StableHeat.Restart.Law.noise_read

