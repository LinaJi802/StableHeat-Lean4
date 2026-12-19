import checks.GapProof
import StableHeat.Gap.Physical

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat
variable {a b : ℝ} {F₀ : ℝ → ℝ}

theorem least_weak (ha : a ∈ Ioo (1:ℝ) 2) :
    IsLeast (eigenvalues a (StableHeat.F a)) (Λ a) := by
  have hb : Form.Bounded (W a) := by
    rw [W_eq ha]
    exact Form.profile_bounded _ (Shooting.canonical_even ha)
  have he : Function.Even (W a) := by
    rw [W_eq ha]
    exact (Shooting.canonical a ha).W_even (Shooting.canonical_even ha)
  rw [spectrum_eq,lambda_agrees ha]
  let G := (Lambda_ground ha).some
  constructor
  · exact ⟨G.unit,G.dunit,G.unit_mem,by rw [G.unit_norm]; norm_num,
      Gap.green hb G.unit_mem (G.unit_classical he)⟩
  rintro b ⟨g,w,hg,hp,hb'⟩
  have h := (G.inequality hb he hg).1
  rw [Gap.cost_eigen hb' hg] at h
  exact le_of_mul_le_mul_right h hp

end Scales

end Manuscript

#print axioms Manuscript.Scales.least_weak

