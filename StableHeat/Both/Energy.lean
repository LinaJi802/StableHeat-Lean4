import StableHeat.Both.Far

/-! Energy of the locations retained in J, and a bound by the smaller
of the two Gaussian averages. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric Jump
variable {a η C : ℝ} {f g : ℝ → ℝ}

def cap (a : ℝ) := Form.Z^(a-1)
def density (a : ℝ) (f g : ℝ → ℝ) (y : ℝ) := K 1 y^a * (f y+g y)
def keep (f g : ℝ → ℝ) (y : ℝ) : Prop :=
  |difference f g| < sum f g/2 ∨ difference f g*(f y-g y) ≤ 0
open scoped Classical in
def energy (a : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  if keep f g y then K 1 y^a * coeff a (f y) (g y) else 0
def Wj (a : ℝ) (f g : ℝ → ℝ) := sum f g ^ (1-a) * ∫ y, energy a f g y
def minor (f g : ℝ → ℝ) := min (bar f) (bar g)

lemma cap_pos (a) : 0 < cap a := rpow_pos_of_pos Form.Z_pos _
lemma min_nn (hf : Slice f) (hg : Slice g) : 0 ≤ minor f g := le_min (bar_nn hf) (bar_nn hg)
lemma min_le (_hf : Slice f) (hg : Slice g) : minor f g ≤ sum f g :=
  (min_le_left _ _).trans (le_add_of_nonneg_right (bar_nn hg))
lemma cap_le (ha : 1 < a) (y) : K 1 y^a ≤ cap a*K 1 y := by
  have h := rpow_le_rpow (K1_pos y).le (K1_bound y) (sub_nonneg.mpr ha.le)
  conv_lhs => rw [← sub_add_cancel a 1,rpow_add_one (K1_pos y).ne']
  exact mul_le_mul_of_nonneg_right h (K1_pos y).le

lemma K1_meas : Measurable (K 1) := (Kc_bb zero_lt_one).meas

lemma density_nn (a) (hf : Slice f) (hg : Slice g) (y) : 0 ≤ density a f g y :=
  mul_nonneg (rpow_nonneg (K1_pos y).le _) (add_nonneg (hf.nn y) (hg.nn y))

lemma density_budget (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    Budget volume (density a f g) (cap a*sum f g) := by
  have hi := hf.integral (Kc_bb zero_lt_one)
  have hj := hg.integral (Kc_bb zero_lt_one)
  have hb : Budget volume (fun y => cap a*(f y*K 1 y+g y*K 1 y)) (cap a*sum f g) := by
    refine ⟨ae_of_all _ fun y => mul_nonneg (cap_pos a).le
      (add_nonneg (mul_nonneg (hf.nn _) (K1_pos _).le) (mul_nonneg (hg.nn _) (K1_pos _).le)),
      (hi.add hj).const_mul _,?_⟩
    rw [integral_const_mul,integral_add hi hj]
    exact le_rfl
  apply hb.mono ((K1_meas.pow_const _).mul (hf.meas.add hg.meas))
    (ae_of_all _ (density_nn _ hf hg))
  filter_upwards with y
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [← add_mul,mul_comm (f y+g y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap_le ha y) (add_nonneg (hf.nn _) (hg.nn _))

lemma far_budget (ha : 1 < a) (hf : Slice f) (hg : Slice g) (η) :
    Budget volume (far a η f g) (cap a*sum f g) := by
  refine (density_budget ha hf hg).mono
    (Measurable.ite (measurableSet_le (measurable_const.mul (hf.meas.add hg.meas))
      (continuous_abs.measurable.comp (hf.meas.sub hg.meas))) ((K1_meas.pow_const _).mul (hf.meas.add hg.meas))
      measurable_const) (ae_of_all _ (far_nn _ _ hf hg)) (ae_of_all _ fun y => ?_)
  unfold far
  split
  · exact le_rfl
  · exact density_nn _ hf hg _

lemma energy_nn (a f g y) : 0 ≤ energy a f g y := by
  unfold energy; split
  · exact mul_nonneg (rpow_nonneg (K1_pos _).le _) (coeff_nn _ _ _)
  · exact le_rfl

lemma Wj_nn (a) (hf : Slice f) (hg : Slice g) : 0 ≤ Wj a f g :=
  mul_nonneg (rpow_nonneg (sum_nn hf hg) _) (integral_nonneg (energy_nn _ _ _))

lemma energy_le (ha : 1 < a) (hf : Slice f) (hg : Slice g) (y) :
    energy a f g y ≤ density a f g y := by
  unfold energy
  split
  · exact mul_le_mul_of_nonneg_left (coeff_sum ha (hf.nn _) (hg.nn _)) (rpow_nonneg (K1_pos _).le _)
  · exact density_nn _ hf hg _

lemma energy_total (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    (∫ y, energy a f g y) ≤ cap a*sum f g :=
  (integral_mono_of_nonneg (ae_of_all _ (energy_nn _ _ _)) (density_budget ha hf hg).int
    (ae_of_all _ (energy_le ha hf hg))).trans (density_budget ha hf hg).le

lemma energy_side (ha : 1 < a) (hf : Slice f) (hg : Slice g)
    {w : ℝ → ℝ} (hw : Slice w)
    (he : ∀ y, keep f g y → |f y-g y| ≤ w y) :
    (∫ y, energy a f g y) ≤ cap a*bar w := by
  rw [bar,pair,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (energy_nn _ _ _))
    ((hw.integral (Kc_bb zero_lt_one)).const_mul _) (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_comm (w y),← mul_assoc]
  unfold energy
  split
  next hk =>
    exact mul_le_mul (cap_le ha y) ((coeff_le ha (hf.nn _) (hg.nn _)).trans (he y hk))
      (coeff_nn _ _ _) (mul_nonneg (cap_pos _).le (K1_pos _).le)
  next => exact mul_nonneg (mul_nonneg (cap_pos _).le (K1_pos _).le) (hw.nn _)

end StableHeat.Both
