import checks.ProfileEnergyPair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}
open StableHeat.Gap
variable {l a : ℝ} {p q : graph}
variable (P : StableHeat.Profile a)
lemma base_mem (he : Function.Even P.F) : H1 P.conjF P.conjV := by
  have h := base_energy P he
  have hF : Continuous P.conjF := continuous_iff_continuousAt.mpr fun t => (P.dconjF t).continuousAt
  have hD : Continuous P.conjV := continuous_iff_continuousAt.mpr fun t => (P.dconjV t).continuousAt
  have m₂ (g : ℝ → ℝ) (hg : Continuous g)
      (hb : ∀ x, g x ^ 2 ≤ P.conjF x ^ 2 + P.conjV x ^ 2) : MemLp g 2 m := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    apply gaussian_integrable.mpr
    have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
    apply h.mono' ((hw.mul (hg.pow 2)).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x) (weight_pos x).le
  exact ⟨m₂ _ hF (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    m₂ _ hD (fun _ => le_add_of_nonneg_left (sq_nonneg _)),
    weak_of_ac (ac_C1 P.dconjF hD) (.of_forall P.dconjF)⟩


theorem base_least (he : Function.Even P.F) :
    IsLeast (pointSpectrum (operator (base_bound P he))) (γ a) := by
  rw [pointSpectrum_eq]
  let G := (base_ground P).some
  have hg : Function.Even P.w := by intro x; rw [StableHeat.Profile.w,StableHeat.Profile.w,he]
  constructor
  · exact ⟨G.unit,G.dunit,G.unit_mem,by rw [G.unit_norm]; norm_num,
      green (base_bound P he) G.unit_mem (G.unit_classical hg)⟩
  rintro b ⟨f,v,hf,hp,hb⟩
  have h := (G.inequality (base_bound P he) hg hf).1
  rw [Gap.cost_eigen hb hf] at h
  exact le_of_mul_le_mul_right h hp

theorem base_domain (he : Function.Even P.F) :
    ∃ x : Space, ⇑x =ᵐ[m] P.conjF ∧
      (x,γ a • x) ∈ (operator (base_bound P he)).graph := by
  have h := base_mem P he
  have hb := base_bound P he
  exact ⟨entry h.f_mem,entry_ae h.f_mem,realized_eigen hb h
    (green hb h fun t => ⟨P.dconjF t,P.dconjV t⟩)⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.base_mem
#print axioms Manuscript.Sobolev.base_least
#print axioms Manuscript.Sobolev.base_domain

