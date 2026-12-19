import checks.LaplaceViaSmooth
import StableHeat.Laws.Process

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Laws Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a : ℝ} {N : Noise a P ℱ} {μ : State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {s t : ℝ≥0} {g : ℝ → ℝ} {F : Sample → ℝ}

lemma smooth_initial_laplace (h : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hg : Data g)
    (t : ℝ≥0) : (∫ ω, coord t g (samples X ω) ∂P) = transform (functionV a g t) μ := by
  have he := laplace_via_smooth h ha hg le_rfl (show (0:ℝ) ≤ t from t.2)
  rw [sub_zero] at he
  have e := (integral_condExp (f := fun w => transform g (X t w)) (μ := P)
    (ℱ.le 0)).symm.trans (integral_congr_ae he)
  apply e.trans
  have eq : (fun ω => transform (functionV a g t) (X 0 ω)) =ᵐ[P]
      (fun _ => transform (functionV a g t) μ) := h.initial.mono fun _ hw => congrArg _ hw
  exact (integral_congr_ae eq).trans (by rw [integral_const,probReal_univ,one_smul])

lemma smooth_step_laplace (h : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hF : History s F) {f : ℝ → ℝ} (hf : Data f) (hg : Data g) (hst : s ≤ t) :
    (∫ ω, (F (samples X ω) * coord s f (samples X ω)) * coord t g (samples X ω) ∂P) =
      ∫ ω, F (samples X ω) *
        coord s (fun y => f y + functionV a g (t-s:ℝ) y) (samples X ω) ∂P := by
  let H := fun w => F w * coord s f w
  let Y := fun ω => coord t g (samples X ω)
  have hm : Measurable[ℱ s] (H ∘ samples X) :=
    h.adapted_history (hF.push le_rfl hf)
  have hh := ((hF.push hst hf).obs.mul (coord_obs t hg))
  have hi : Integrable ((H ∘ samples X) * Y) P :=
    Observable.int ⟨hh.meas.comp h.sample_meas,fun _ => hh.mem _⟩ P
  have hy : Integrable Y P := h.transform_integrable t.2 hg.meas hg.nn
  change (∫ ω, ((H ∘ samples X) * Y) ω ∂P) = _
  rw [← integral_condExp (ℱ.le (s:ℝ))]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi hy,
    laplace_via_smooth h ha hg s.2 (show (s:ℝ) ≤ t from hst)] with ω h₁ h₂
  change P[Y | ℱ s] ω = _ at h₂
  rw [h₁,Pi.mul_apply,h₂]
  simp only [Function.comp_apply,H,coord,samples,transform,
    eval_add _ hf.toBB (hg.sol ha _).toBB,neg_add,exp_add,mul_assoc]
  rfl

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ m'} {N' : Noise a Q 𝓖} {X' : SPDE.Path Ω'} {u' : SPDE.Density Ω'}

lemma smooth_same_history (h : SPDE.Solution N μ X u) (k : SPDE.Solution N' μ X' u')
    (ha : a ∈ Ioo (1:ℝ) 2) (hF : History t F) (hg : Data g) :
    (∫ ω, F (samples X ω) * coord t g (samples X ω) ∂P) =
      ∫ ω, F (samples X' ω) * coord t g (samples X' ω) ∂Q := by
  induction hF generalizing g with
  | one t =>
    simp only [one_mul,smooth_initial_laplace h ha hg t,smooth_initial_laplace k ha hg t]
  | @push s t F f hv hst hf ih =>
    rw [smooth_step_laplace h ha hv hf hg hst,smooth_step_laplace k ha hv hf hg hst]
    exact ih (hf.add (hg.sol ha _))

/-- Law on the product σ-algebra on all nonnegative real times. -/
theorem smooth_same_law (h : SPDE.Solution N μ X u) (k : SPDE.Solution N' μ X' u')
    (ha : a ∈ Ioo (1:ℝ) 2) :
    P.map (samples X) = Q.map (samples X') := by
  apply histories_ext
  rintro F ⟨t,hF⟩
  rw [integral_map h.sample_meas.aemeasurable hF.obs.meas.aestronglyMeasurable,
    integral_map k.sample_meas.aemeasurable hF.obs.meas.aestronglyMeasurable]
  have h₀ : Data (fun _ => (0:ℝ)) := ⟨BB.const 0,fun _ => le_rfl⟩
  simpa only [coord,transform,SPDE.eval,integral_zero,neg_zero,exp_zero,mul_one]
    using smooth_same_history h k ha hF h₀

end Details

end Manuscript

#print axioms Manuscript.Details.smooth_initial_laplace
#print axioms Manuscript.Details.smooth_step_laplace
#print axioms Manuscript.Details.smooth_same_history
#print axioms Manuscript.Details.smooth_same_law

