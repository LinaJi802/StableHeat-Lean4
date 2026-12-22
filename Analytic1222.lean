import EndpointOdd1222
import StableHeat.Critical

/-! Proposition 2.14. The sign at 19/10 can also be derived from
Appendix A.1 and strict monotonicity. No value of the interior-only
shooting function at 2 is used in this argument. -/
noncomputable section
namespace StableHeat.Endpoint1222
open Set Filter Topology

theorem interior_limit : Tendsto Lambda (𝓝[<] (2:ℝ)) (𝓝 Λ₂) := by
  apply level_limit.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num)] with a ha
  exact ((Lambda_eq ha).trans (Λ_eq ha)).symm

/-- Continuous extension with the endpoint specified by (profile) and (lambda). -/
def spectrum (a : ℝ) : ℝ := if a = 2 then Λ₂ else Lambda a

theorem left_continuous : ContinuousWithinAt spectrum (Iio 2) 2 := by
  change Tendsto spectrum (𝓝[<] (2:ℝ)) (𝓝 (spectrum 2))
  rw [show spectrum 2 = Λ₂ by simp [spectrum]]
  apply interior_limit.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num)] with a ha
  exact (ite_eq_right ha.2.ne).symm

theorem analytic_signs : 1 < Lambda (19/10) ∧ Λ₂ < 1 := by
  obtain ⟨h₀,h₁,h₂,_⟩ := endpoints
  have hl : StableHeat.lower ∈ Ioo (1:ℝ) 2 := ⟨by linarith,h₁.trans h₂⟩
  exact ⟨certificate.1.trans (Lambda_strict ⟨by norm_num,by norm_num⟩ hl h₀),lt_one⟩

theorem analytic_root : ∃! c : ℝ, c ∈ Ioo (19/10:ℝ) 2 ∧ Lambda c = 1 := by
  have hc := critical_spec
  refine ⟨critical,⟨⟨endpoints.1.trans hc.bracket.1,hc.domain.2⟩,hc.at_c⟩,?_⟩
  rintro a ⟨ha,he⟩
  exact hc.unique a ⟨by linarith [ha.1],ha.2⟩ he

theorem proposition214 :
    ContinuousWithinAt spectrum (Iio 2) 2 ∧ 1 < spectrum (19/10) ∧
    spectrum 2 < 1 ∧ ∃! c : ℝ, c ∈ Ioo (19/10:ℝ) 2 ∧ spectrum c = 1 := by
  refine ⟨left_continuous,?_,?_,?_⟩
  · simpa [spectrum,show (19/10:ℝ) ≠ 2 by norm_num] using analytic_signs.1
  · simpa [spectrum] using analytic_signs.2
  obtain ⟨c,⟨hc,he⟩,hu⟩ := analytic_root
  refine ⟨c,⟨hc,by simpa [spectrum,hc.2.ne] using he⟩,?_⟩
  rintro a ⟨ha,h⟩
  exact hu a ⟨ha,by simpa [spectrum,ha.2.ne] using h⟩

theorem growth_exponent {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) :
    1 < p a ∧ p a < 10/9 := critical_spec.growth_range ha hl

end StableHeat.Endpoint1222

#print axioms StableHeat.Endpoint1222.interior_limit
#print axioms StableHeat.Endpoint1222.left_continuous
#print axioms StableHeat.Endpoint1222.analytic_signs
#print axioms StableHeat.Endpoint1222.analytic_root
#print axioms StableHeat.Endpoint1222.proposition214
#print axioms StableHeat.Endpoint1222.growth_exponent
