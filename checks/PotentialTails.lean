import checks.IndependentSpectrum
import checks.GaussianProfileUniqueness
import checks.PotentialContact

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
theorem ratio_majorant (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2) (hab : a < b) :
    ∃ D > 0, ∃ C > 0, ∀ x, StableHeat.W b x / StableHeat.W a x ∈ Ioc (0:ℝ)
      (C * exp (-D*x^2)) := by
  let P := Shooting.canonical a ha
  let Q := Shooting.canonical b hb
  have hbp := sub_pos.mpr hb.1
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show max ((a-1)/2/(b-1)) (1/4) < 1/2 by
      rw [max_lt_iff,div_lt_iff₀ hbp]
      constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  have h₃ : 0 < (b-1)*d - (a-1)/2 := by
    rw [div_lt_iff₀ hbp] at h₁
    linarith
  obtain ⟨A,hA⟩ := P.log_lower
  obtain ⟨B,hB⟩ := Q.log_upper h₂ hd'
  rw [W_eq ha,W_eq hb]
  refine ⟨_,h₃,_,exp_pos (log b + (b-1)*B - (log a + (a-1)*A)),fun x =>
    ⟨div_pos (Q.W_pos x) (P.W_pos x),?_⟩⟩
  rw [← exp_add,← log_le_iff_le_exp (div_pos (Q.W_pos x) (P.W_pos x)),
    log_div (Q.W_pos _).ne' (P.W_pos _).ne',Q.logW_eq,P.logW_eq]
  linarith only [mul_le_mul_of_nonneg_left (hA x) (sub_pos.mpr ha.1).le,
    mul_le_mul_of_nonneg_left (hB x) hbp.le]

theorem ratio_vanishes (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2) (hab : a < b) :
    Tendsto (fun x => StableHeat.W b x / StableHeat.W a x) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨D,hD,C,_,h⟩ := ratio_majorant ha hb hab
  have he : Tendsto (fun x : ℝ => C * exp (-D*x^2)) (cocompact ℝ) (𝓝 0) := by
    have hh := ((tendsto_pow_atTop (n:=2) (α:=ℝ) (by decide)).comp
      (tendsto_norm_cocompact_atTop (E:=ℝ))).const_mul_atTop hD
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs,mul_zero,neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun x => (h x).1.le) (fun x => (h x).2)

theorem ordered_W (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2) (hab : a < b) (x) :
    StableHeat.W b x < StableHeat.W a x := by
  rw [W_eq ha,W_eq hb]
  exact compare_potentials _ _ hab x

end Projection

end Manuscript

#print axioms Manuscript.Projection.ratio_majorant
#print axioms Manuscript.Projection.ratio_vanishes
#print axioms Manuscript.Projection.ordered_W
