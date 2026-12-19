import StableHeat.Cut.Effective

/-! The actual-mass coordinate r = z u^(1/α). The endpoint convention
in the jump band is immaterial, and the scaling constant is explicit. -/
noncomputable section
namespace StableHeat.Mix
open Set Real MeasureTheory Filter Topology Levy SPDE.Dynkin
open scoped ENNReal
variable {a d h x : ℝ}

def massFactor (a : ℝ) := cAlpha a * (1 - (2:ℝ)^(1-a))/(a-1)

lemma massFactor_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < massFactor a :=
  div_pos (mul_pos (c_pos ha) (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (sub_neg.mpr ha.1)))) (sub_pos.mpr ha.1)

lemma band_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫ r in Icc d (2*d), r ∂nu a) = massFactor a*d^(1-a) := by
  have hl : d ≤ 2*d := by linarith
  let _ : NullSingletonClass (nu a) := by unfold nu; infer_instance
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
    ← intervalIntegral.integral_Ioi_sub_Ioi (Cut.large_int ha hd) hl,
    large ha hd,large ha (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,massFactor]
  ring

lemma jump_integral (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    (∫ r in Icc (h^p a) (2*h^p a), r ∂nu a) = massFactor a*h⁻¹ := by
  have hp := sub_pos.mpr ha.1
  rw [band_integral ha (by positivity),← rpow_mul hh.le,
    show p a*(1-a) = -1 by unfold p; field_simp; ring,rpow_neg_one]

def bandSize (a h : ℝ) : ℝ → ℝ≥0∞ := (Icc (h^p a) (2*h^p a)).indicator ENNReal.ofReal

lemma bandSize_meas (a h) : Measurable (bandSize a h) :=
  measurable_id'.ennreal_ofReal.indicator measurableSet_Icc

theorem physical_mass (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hx : 0 ≤ x) :
    (∫⁻ z, bandSize a h (root a x*z) ∂nu a) =
      ENNReal.ofReal (massFactor a*h⁻¹) * ENNReal.ofReal x := by
  have he := jump_integral ha hh
  have hf := massFactor_pos ha
  have hi := Integrable.of_integral_ne_zero (he.trans_ne (by positivity))
  have hn : ∀ᵐ r ∂(nu a).restrict (Icc (h^p a) (2*h^p a)), 0 ≤ r :=
    (ae_restrict_of_ae (Levy.ae_pos a)).mono fun _ hr => hr.le
  rw [Cut.rescale (zero_lt_one.trans ha.1) hx (bandSize_meas a h) (by simp [bandSize]),
    mul_comm,← he,ofReal_integral_eq_lintegral_ofReal hi hn,bandSize,lintegral_indicator measurableSet_Icc]

end StableHeat.Mix
