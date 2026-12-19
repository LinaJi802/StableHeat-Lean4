import checks.ThresholdIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {δ z K : ℝ}

def cutIntegral (u v : SPDE.Density Ω) (h δ a B : ℝ) (p : Site Ω) :=
  ∫ ξ in Ioi δ, ξ^(-a)*thin u v h ξ B p

lemma integrate_cutoffs (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hl : δ ≤ B) (hK : 0 < K)
    (hf : ∀ ξ ≥ δ, Budget (zone θ P τ T) (thin u v h ξ B) (K*threshold a B ξ)) :
    Budget (zone θ P τ T) (cutIntegral u v h δ a B) (K*tierIntegral a δ B) := by
  let F : ℝ × Site Ω → ℝ := fun z => z.1^(-a)*thin u v h z.1 B z.2
  have hm : Measurable F := (measurable_fst.pow_const _).mul
    (mthin hx.predictable hy.predictable h B measurable_snd measurable_fst)
  have hb := (threshold_budget ha hd hl).scale hK.le
  have hi : ∀ᵐ ξ ∂volume.restrict (Ioi δ),
      Budget (zone θ P τ T) (fun p => F (ξ,p)) (K*(ξ^(-a)*threshold a B ξ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ' := hd.trans hξ
    rw [mul_left_comm K]
    exact (hf ξ (show δ < ξ from hξ).le).scale (show 0 ≤ ξ^(-a) by positivity)
  have hn : 0 ≤ᵐ[(volume.restrict (Ioi δ)).prod (zone θ P τ T)] F :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).mpr
      (hi.mono fun _ h' => h'.nn)
  exact (Budget.prod hm hn hb hi).integrate

end Details

end Manuscript

#print axioms Manuscript.Details.cutIntegral
#print axioms Manuscript.Details.integrate_cutoffs
