import checks.Contract
import checks.SpectralStatement

/-!
# Left limits for stable_1222.tex, Proposition 2.14 and Remark 2.15

The spectral function below is used only on the open interval (1,2).
The infimum identifies its unique limit from the left. Identifying that
number with the Gaussian variational value for the quadratic profile, or
with the exponent of Li and Sun, requires a separate endpoint argument.
-/

noncomputable section
namespace Manuscript.Stable1222
open Set Filter Topology

def leftSpectrum : ℝ := sInf (Λ '' Ioo (1 : ℝ) 2)

private theorem spectrum_nonempty : (Λ '' Ioo (1 : ℝ) 2).Nonempty :=
  ⟨Λ (3/2), 3/2, ⟨by norm_num, by norm_num⟩, rfl⟩

private theorem spectrum_lower {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2) :
    1/2 < Λ a := by
  change 1/2 < StableHeat.Statement.eigenvalue a
  rw [StableHeat.Statement.eigenvalue_eq ha]
  refine lt_trans ?_ (StableHeat.Lambda_bounds ha).1
  unfold StableHeat.γ
  linarith only [StableHeat.one_lt_p ha]

private theorem spectrum_bdd : BddBelow (Λ '' Ioo (1 : ℝ) 2) := by
  refine ⟨1/2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (spectrum_lower ha).le

/-- The lower bound here is non-strict. The upper bound follows from the
upper rational endpoint in Appendix A, which is strictly below 2. -/
theorem spectrum_range : 1/2 ≤ leftSpectrum ∧ leftSpectrum < 1 := by
  constructor
  · apply le_csInf spectrum_nonempty
    rintro _ ⟨a, ha, rfl⟩
    exact (spectrum_lower ha).le
  · refine lt_of_le_of_lt ?_ Manuscript.enclosure.2
    exact csInf_le spectrum_bdd ⟨1.91668358684080517, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem spectrum_limit : Tendsto Λ (𝓝[<] (2 : ℝ)) (𝓝 leftSpectrum) := by
  have ha : StrictAntiOn Λ (Ioo (1 : ℝ) 2) := (Manuscript.main.{0}).2.1
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with a h
    exact hb.trans_le (csInf_le spectrum_bdd ⟨a, h, rfl⟩)
  · intro b hb
    obtain ⟨_, ⟨a, h, rfl⟩, hab⟩ := exists_lt_of_csInf_lt spectrum_nonempty hb
    filter_upwards [Ioo_mem_nhdsLT h.2] with x hx
    exact (ha h ⟨h.1.trans hx.1, hx.2⟩ hx.1).trans hab

theorem unique_left_limit {l : ℝ} (hl : Tendsto Λ (𝓝[<] (2 : ℝ)) (𝓝 l)) :
    l = leftSpectrum :=
  tendsto_nhds_unique hl spectrum_limit

private theorem exponent_limit :
    Tendsto (fun a : ℝ => a) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem power_limit : Tendsto power (𝓝[<] (2 : ℝ)) (𝓝 1) := by
  have h : Tendsto power (𝓝[<] (2 : ℝ)) (𝓝 (1 / ((2 : ℝ) - 1))) :=
    tendsto_const_nhds.div (exponent_limit.sub_const 1) (by norm_num)
  norm_num at h
  exact h

theorem gamma_limit : Tendsto gamma (𝓝[<] (2 : ℝ)) (𝓝 (1/2)) := by
  have h : Tendsto gamma (𝓝[<] (2 : ℝ)) (𝓝 (1 - 1/2)) :=
    power_limit.sub_const (1/2)
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
  exact h

theorem rho_limit :
    Tendsto rho (𝓝[<] (2 : ℝ)) (𝓝 (leftSpectrum - 1/2)) := by
  have h : Tendsto rho (𝓝[<] (2 : ℝ)) (𝓝 (leftSpectrum + 1/2 - 1)) :=
    (spectrum_limit.add_const (1/2)).sub power_limit
  rw [show leftSpectrum + 1/2 - 1 = leftSpectrum - 1/2 by ring] at h
  exact h

/-- `rate` in the base project denotes the manuscript's q. -/
theorem rate_limit :
    Tendsto rate (𝓝[<] (2 : ℝ)) (𝓝 (2 * leftSpectrum - 1)) := by
  have h : Tendsto rate (𝓝[<] (2 : ℝ))
      (𝓝 (2 * (2 - 1) * (leftSpectrum - 1/2) / (3 - 2))) :=
    (((exponent_limit.sub_const 1).const_mul 2).mul rho_limit).div
      (exponent_limit.const_sub 3) (by norm_num)
  rw [show 2 * (2 - 1) * (leftSpectrum - 1/2) / (3 - 2) =
    2 * leftSpectrum - 1 by ring] at h
  exact h

theorem admissible_limits :
    Tendsto (fun a => 2 * power a) (𝓝[<] (2 : ℝ)) (𝓝 2) ∧
    Tendsto (fun a => 3 - 2 * rho a) (𝓝[<] (2 : ℝ)) (𝓝 (4 - 2 * leftSpectrum)) := by
  constructor
  · simpa only [mul_one] using power_limit.const_mul 2
  · have h := (rho_limit.const_mul 2).const_sub 3
    rw [show 3 - 2 * (leftSpectrum - 1/2) = 4 - 2 * leftSpectrum by ring] at h
    exact h

/-- Every fixed B in the interior of the limiting interval is admissible
for all stable indices sufficiently close to two from below. -/
theorem admissible_eventually {B : ℝ} (hB : B ∈ Ioo 2 (4 - 2 * leftSpectrum)) :
    ∀ᶠ a in 𝓝[<] (2 : ℝ), B ∈ Ioo (2 * power a) (3 - 2 * rho a) := by
  filter_upwards [admissible_limits.1.eventually (gt_mem_nhds hB.1),
    admissible_limits.2.eventually (lt_mem_nhds hB.2)] with a hl hu
  exact ⟨hl, hu⟩

end Manuscript.Stable1222

#print axioms Manuscript.Stable1222.spectrum_range
#print axioms Manuscript.Stable1222.spectrum_limit
#print axioms Manuscript.Stable1222.unique_left_limit
#print axioms Manuscript.Stable1222.power_limit
#print axioms Manuscript.Stable1222.gamma_limit
#print axioms Manuscript.Stable1222.rho_limit
#print axioms Manuscript.Stable1222.rate_limit
#print axioms Manuscript.Stable1222.admissible_limits
#print axioms Manuscript.Stable1222.admissible_eventually
