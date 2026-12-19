import checks.GeometricStatement
import checks.IndependentSpectrum
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


variable {a : ℝ} {φ : ℝ → ℝ}

lemma p_bounds (ha : a ∈ Ioo (1:ℝ) 2) :
    Form.Bounded (W a) ∧ Function.Even (W a) := by
  rw [W_eq ha]
  exact ⟨Form.profile_bounded _ (Shooting.canonical_even ha),
    (Shooting.canonical a ha).W_even (Shooting.canonical_even ha)⟩

theorem normalized_iff (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    Eigenfunction a (F a) φ ↔ φ = E.unit := by
  obtain ⟨hb,he⟩ := p_bounds ha
  constructor
  · rintro ⟨v,h,hr,hp⟩
    obtain ⟨hv,hn⟩ := unit_iff.mp h
    rw [energy_eq,Projection.raw_lambda ha] at hr
    obtain ⟨c,hc⟩ := E.simple hb he hv hn hr
    have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hp x).2.1.continuousAt
    have hg : Continuous E.unit :=
      continuous_iff_continuousAt.mpr fun x => (E.unit_classical he x).1.continuousAt
    have heq := Measure.eq_of_ae_eq
      ((gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).ae_le hc)
      hφ (continuous_const.mul hg)
    have hcp : 0 < c :=
      pos_of_mul_pos_left ((hp 0).1.trans_eq (congrFun heq 0)) (E.unit_pos 0).le
    have hu := E.unit_norm
    unfold Form.normSq at hn hu
    rw [heq] at hn
    simp only [mul_pow,integral_const_mul,hu,mul_one] at hn
    have h₁ : c = 1 := by nlinarith
    simpa only [h₁,one_mul] using heq
  rintro rfl
  refine ⟨E.dunit,unit_iff.mpr ⟨E.unit_mem,E.unit_norm⟩,?_,?_⟩
  · rw [energy_eq,Projection.raw_lambda ha]
    exact E.unit_cost hb he
  · rw [Projection.raw_lambda ha]
    exact fun x => ⟨E.unit_pos x,E.unit_classical he x⟩

theorem normalized_unique (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃! φ, Eigenfunction a (F a) φ := by
  obtain ⟨E⟩ := ground ha
  exact ⟨E.unit,(normalized_iff ha E).mpr rfl,fun _ h => (normalized_iff ha E).mp h⟩

end Manuscript

#print axioms Manuscript.normalized_iff
#print axioms Manuscript.normalized_unique

