import checks.WeightHeat
import checks.TrueGradient
import StableHeat.Pointwise.Physical

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

def DCap (f : ℝ → ℝ) (h C : ℝ) : Prop :=
  DifferentiableAt ℝ f h ∧ ‖deriv f h‖ ≤ C

lemma DCap.of_deriv {f : ℝ → ℝ} (hd : HasDerivAt f t h) (ht : ‖t‖ ≤ C) :
    DCap f h C := ⟨hd.differentiableAt,hd.deriv.symm ▸ ht⟩

variable {S : Set ℝ} {ν : Measure Ω} {F : ℝ → Ω → ℝ} {A : Ω → ℝ}

lemma derivative_meas (hs : S ∈ 𝓝 h)
    (hm : ∀ r ∈ S, AEStronglyMeasurable (F r) ν)
    (hd : ∀ᵐ w ∂ν, DifferentiableAt ℝ (fun r => F r w) h) :
    AEStronglyMeasurable (fun w => deriv (fun r => F r w) h) ν := by
  classical
  let G (t : ℝ) (w : Ω) := if h+t ∈ S then t⁻¹*(F (h+t) w-F h w) else 0
  have hm' (t : ℝ) : AEStronglyMeasurable (G t) ν := by
    by_cases ht : h+t ∈ S
    · simpa only [G,ite_eq_left ht,Pi.sub_apply] using
        ((hm (h+t) ht).sub (hm h (mem_of_mem_nhds hs))).const_mul t⁻¹
    simpa only [G,ite_eq_right ht] using (aestronglyMeasurable_const (b := (0:ℝ)) (μ := ν))
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hm' ?_
  filter_upwards [hd] with w hw
  have he : Tendsto (fun t => h+t) (𝓝[>] 0) (𝓝 h) := by
    simpa using tendsto_const_nhds (x := h) |>.add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
  refine hw.hasDerivAt.tendsto_slope_zero_right.congr' ?_
  filter_upwards [he.eventually hs] with t ht
  change h+t ∈ S at ht
  simp only [G,ite_eq_left ht,smul_eq_mul]

lemma integrate_derivative (hs : S ∈ 𝓝 h)
    (hm : ∀ r ∈ S, AEStronglyMeasurable (F r) ν) (hi : Integrable (F h) ν)
    (ha : Integrable A ν)
    (hd : ∀ᵐ w ∂ν, ∀ r ∈ S, DCap (fun t => F t w) r (A w)) :
    Integrable (fun w => deriv (fun t => F t w) h) ν ∧
    HasDerivAt (fun t => ∫ w, F t w ∂ν) (∫ w, deriv (fun t => F t w) h ∂ν) h ∧
    DCap (fun t => ∫ w, F t w ∂ν) h (∫ w, A w ∂ν) := by
  have hh := mem_of_mem_nhds hs
  have hf := derivative_meas hs hm (hd.mono fun _ hw => (hw h hh).1)
  obtain ⟨ht,hg⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r w => deriv (fun t => F t w) r) hs
    (mem_of_superset hs hm) hi hf (hd.mono fun _ hw r hr => (hw r hr).2) ha
      (hd.mono fun _ hw r hr => (hw r hr).1.hasDerivAt)
  exact ⟨ht,hg,DCap.of_deriv hg (norm_integral_le_of_norm_le ha
    (hd.mono fun _ hw => (hw h hh).2))⟩

end Details

end Manuscript

#print axioms Manuscript.Details.DCap.of_deriv
#print axioms Manuscript.Details.derivative_meas
#print axioms Manuscript.Details.integrate_derivative

