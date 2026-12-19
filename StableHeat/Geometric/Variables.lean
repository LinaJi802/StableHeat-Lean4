import StableHeat.Geometric.Rate

/-! The Jacobian for the full common mark is the inverse heat time.
The two density rescalings are the same, including at zero. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal
variable {a h : ℝ} {b c : ℝ → ℝ}

lemma jacobian (ha : 1 < a) (hh : 0 < h) :
    √h * markScale a h^(-a) = h⁻¹ := by
  have hp := zero_lt_one.trans ha
  rw [markScale,sqrt_eq_rpow,← rpow_mul hh.le,← rpow_add hh,
    show 1/2+3/(2*a)*(-a) = (-1 : ℝ) by field_simp; ring, rpow_neg_one]

lemma change_mark (ha : 1 < a) (hh : 0 < h) (x : ℝ)
    {L : ℝ × ℝ → ℝ≥0∞} (hm : Measurable L) :
    (∫⁻ z, L z ∂spatial a) = ENNReal.ofReal h⁻¹ * ∫⁻ z, L (mark a h x z) ∂spatial a := by
  have hm' : Measurable (fun z => L (mark a h x z)) :=
    hm.comp (show Measurable (mark a h x) by unfold mark; fun_prop)
  have hs : 0 < markScale a h := rpow_pos_of_pos hh _
  rw [spatial,lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm'.aemeasurable,
    Levy.affine_lintegral (sqrt_pos.mpr hh) x (hm.lintegral_prod_right' (ν := nu a)),
    ← jacobian ha hh,ENNReal.ofReal_mul (sqrt_nonneg _),mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => Levy.dilate hs a (f := fun l => L (x+√h*z,l))
    (hm.comp (measurable_const.prodMk measurable_id'))

lemma change_variables (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (E : Ground a)
    (hb : Measurable b) (hc : Measurable c) (hb' : ∀ y, 0 ≤ b y) (hc' : ∀ y, 0 ≤ c y) (x : ℝ) :
    physical E h x b c = ENNReal.ofReal h⁻¹ * (ENNReal.ofReal (h^(-ρ a (Lambda a))) *
      H E (rescale a h x b) (rescale a h x c)) := by
  have hm : Measurable (fun z => ENNReal.ofReal (2*toll a
      (kernel (p a) h x (F a)) (kernel (Lambda a+1/2) h x (G E)) b c z)) :=
    (measurable_const.mul (mtoll a
      (mkernel (spectral.1 a ha).smooth.continuous.measurable _ measurable_const measurable_const)
      (mkernel (G_cont E).measurable _ measurable_const measurable_const)
      (mconst hb) (mconst hc) measurable_id')).ennreal_ofReal
  rw [physical,H,rate,change_mark ha.1 hh x hm,rate]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [toll_scale ha hh E hb' hc',mul_left_comm,ENNReal.ofReal_mul (rpow_nonneg hh.le _)]

end StableHeat.Geometric
