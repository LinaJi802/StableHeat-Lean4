import checks.GapStatement
import checks.SpectralProof
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat

variable {a : ℝ} {g w : ℝ → ℝ}

theorem sobolev_iff : Sobolev g w ↔ Form.H1 g w :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.f_mem,h.v_mem,h.weak⟩⟩

theorem spectrum_eq (a : ℝ) : eigenvalues a (F a) = Gap.spectrum (W a) := by
  ext b
  constructor
  · rintro ⟨g,w,hg,hp,he⟩
    exact ⟨g,w,sobolev_iff.mp hg,hp,fun f v hf => he f v (sobolev_iff.mpr hf)⟩
  rintro ⟨g,w,hg,hp,he⟩
  exact ⟨g,w,sobolev_iff.mpr hg,hp,fun f v hf => he f v (sobolev_iff.mp hf)⟩

theorem sharp_gap (ha : a ∈ Ioo (1:ℝ) 2) : SharpGap a := by
  have hgap : gap a = Gap.delta a := by rw [Gap.delta_eq ha,gap,lambda_agrees ha]; rfl
  have hd := Gap.delta_bounds ha
  refine ⟨⟨F a,(Statement.isProfile_iff ha).mpr rfl,?_⟩,hgap.symm ▸ hd,?_⟩
  · rw [spectrum_eq,lambda_agrees ha]
    exact Gap.next_eigenvalue ha
  have hr : 0 < rho a := by
    rw [rho_agrees ha,ρ]
    have h := (Lambda_bounds ha).1
    unfold γ at h
    linarith
  rw [omega,hgap]
  exact div_pos (lt_min (lt_min zero_lt_one (mul_pos (sub_pos.mpr ha.1) hr)) hd.1)
    (by norm_num)

end Scales

end Manuscript

#print axioms Manuscript.Scales.sobolev_iff
#print axioms Manuscript.Scales.spectrum_eq
#print axioms Manuscript.Scales.sharp_gap

