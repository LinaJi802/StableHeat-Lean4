import StableHeat.Scarce.Uniform

/-! Exact transformation of the Lévy intensity to constant intensity in the tail coordinate. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

variable {Z θ v : ℝ} {F : ℝ → ℝ≥0∞}


def chart (a Z z : ℝ) := (z/Z)^(-a)
def quant (a Z v : ℝ) := Z*v^(-a)⁻¹
def factor (a Z : ℝ) := cAlpha a*Z^(-a)/a
lemma factor_pos (ha : a ∈ Ioo (1:ℝ) 2) (hZ : 0 < Z) : 0 < factor a Z :=
  div_pos (mul_pos (c_pos ha) (rpow_pos_of_pos hZ _)) (zero_lt_one.trans ha.1)
lemma chart_pos (a) (hZ : 0 < Z) (hz : 0 < z) : 0 < chart a Z z :=
  rpow_pos_of_pos (div_pos hz hZ) _
lemma quant_pos (a) (hZ : 0 < Z) (hv : 0 < v) : 0 < quant a Z v :=
  mul_pos hZ (rpow_pos_of_pos hv _)
lemma chart_quant (ha : 0 < a) (hZ : 0 < Z) (hv : 0 < v) :
    chart a Z (quant a Z v) = v := by
  rw [chart,quant,mul_div_cancel_left₀ _ hZ.ne',rpow_inv_rpow hv.le (neg_ne_zero.mpr ha.ne')]
lemma quant_chart (ha : 0 < a) (hZ : 0 < Z) (hz : 0 < z) :
    quant a Z (chart a Z z) = z := by
  rw [quant,chart,rpow_rpow_inv (div_pos hz hZ).le (neg_ne_zero.mpr ha.ne'),mul_div_cancel₀ _ hZ.ne']
lemma chart_lt (ha : 0 < a) (hZ : 0 < Z) (hz : 0 < z) (hv : 0 < v) :
    chart a Z z < v ↔ quant a Z v < z := by
  conv_lhs => rhs; rw [← chart_quant ha hZ hv]
  rw [chart,chart,rpow_lt_rpow_iff_of_neg (div_pos hz hZ)
    (div_pos (quant_pos a hZ hv) hZ) (neg_neg_of_pos ha),div_lt_div_iff_of_pos_right hZ]

lemma chart_Iio (ha : a ∈ Ioo (1:ℝ) 2) (hZ : 0 < Z) (v : ℝ) :
    ((nu a).map (chart a Z)) (Iio v) = ENNReal.ofReal (factor a Z)*ENNReal.ofReal v := by
  rw [Measure.map_apply (by unfold chart; fun_prop) measurableSet_Iio]
  rcases le_or_gt v 0 with hv|hv
  · rw [ENNReal.ofReal_of_nonpos hv,mul_zero]
    exact measure_eq_zero_iff_ae_notMem.mpr ((ae_pos a).mono fun z hz =>
      not_lt.mpr (hv.trans (chart_pos a hZ hz).le))
  have ha' := zero_lt_one.trans ha.1
  have he : chart a Z ⁻¹' Iio v =ᵐ[nu a] Ioi (quant a Z v) :=
    (ae_pos a).mono fun z hz => chart_lt ha' hZ hz hv
  rw [measure_congr he]
  have hp := quant_pos a hZ hv
  have hi := ofReal_integral_eq_lintegral_ofReal (Cut.tail_int ha hp) (ae_of_all _ fun _ => zero_le_one)
  rw [tail ha hp] at hi
  simp only [ENNReal.ofReal_one,setLIntegral_one] at hi
  rw [← hi,← ENNReal.ofReal_mul (factor_pos ha hZ).le,quant,mul_rpow hZ.le
    (rpow_nonneg hv.le _),rpow_inv_rpow hv.le (neg_ne_zero.mpr ha'.ne'),factor]
  congr 1; ring

lemma chart_map (ha : a ∈ Ioo (1:ℝ) 2) (hZ : 0 < Z) :
    (nu a).map (chart a Z) = ENNReal.ofReal (factor a Z) • volume.restrict (Ioi 0) := by
  let m : Measure ℝ := ENNReal.ofReal (factor a Z) • volume.restrict (Ioi 0)
  have he x : m (Iio x) = ((nu a).map (chart a Z)) (Iio x) := by
    unfold m
    rw [chart_Iio ha hZ,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iio,
      Set.inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero]
  have hf x : ((nu a).map (chart a Z)) (Iio x) ≠ ∞ := by
    rw [chart_Iio ha hZ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine Measure.ext_of_Ico' _ m (fun _ y _ =>
    ne_top_of_le_ne_top (hf y) (measure_mono Ico_subset_Iio_self)) ?_
  intro x y h
  have hxy : Iio x ⊆ Iio y := Iio_subset_Iio h.le
  rw [show Ico x y = Iio y \ Iio x by ext; simp,
    measure_sdiff hxy measurableSet_Iio.nullMeasurableSet (hf x),
    measure_sdiff hxy measurableSet_Iio.nullMeasurableSet ((he x).trans_ne (hf x)),he,he]

lemma chart_integral (ha : a ∈ Ioo (1:ℝ) 2) (hZ : 0 < Z) (hm : Measurable F) :
    (∫⁻ z, F z ∂nu a) = ENNReal.ofReal (factor a Z) * ∫⁻ v in Ioi (0:ℝ), F (quant a Z v) := by
  rw [← smul_eq_mul,← lintegral_smul_measure,← chart_map ha hZ,lintegral_map (f := fun v => F (quant a Z v))
    (hm.comp (show Measurable (quant a Z) by unfold quant; fun_prop))
    (show Measurable (chart a Z) by unfold chart; fun_prop)]
  exact lintegral_congr_ae ((ae_pos a).mono fun z hz =>
    congrArg F (quant_chart (zero_lt_one.trans ha.1) hZ hz).symm)

end StableHeat.Selection

