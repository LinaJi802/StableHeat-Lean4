import StableHeat.Transform.Joint

/-! Approximating the tilt by nonnegative finite differences. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def bump (z : ℝ) := z*exp (-z)
def tilt (a ε w : ℝ) := bump (pulse a ε*w)
def factor (δ w : ℝ) := (1-exp (-(δ*w)))/δ

lemma bump_bd (hz : 0 ≤ z) : bump z ∈ Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg hz (exp_pos _).le,?_⟩
  rw [bump,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp z]

lemma tilt_bd (a : ℝ) (hε : 0 < ε) (hw : 0 ≤ z) : tilt a ε z ∈ Icc (0:ℝ) 1 :=
  bump_bd (mul_nonneg (pulse_pos a hε).le hw)

lemma factor_bd (hd : 0 < δ) (hz : 0 ≤ z) :
    factor δ z ∈ Icc (0:ℝ) z ∧ z - factor δ z ≤ δ*z^2 := by
  have he := mul_nonneg hd.le hz
  have hh := small_exp he
  have hp := (div_le_iff₀ (by positivity : 0 < 1 + δ*z)).mp hh.1
  rw [factor]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr he))) hd.le,
    (div_le_iff₀' hd).mpr hh.2⟩,?_⟩
  rw [sub_le_comm,le_div_iff₀ hd]
  linarith only [hp,mul_le_mul_of_nonneg_right hh.2 he]

lemma factor_lim (hz : 0 ≤ z) : Tendsto (fun n => factor (mesh n) z) atTop (𝓝 z) := by
  have he := (mesh_limit.mono_right nhdsWithin_le_nhds).mul_const (z^2)
  rw [zero_mul] at he
  have he' := he.const_sub z
  rw [sub_zero] at he'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he' tendsto_const_nhds
    (fun n => sub_le_comm.mp (factor_bd (mesh_pos n) hz).2)
    (fun n => (factor_bd (mesh_pos n) hz).1.2)

def weightedZ (a ε : ℝ) (u : Density Ω) (X : Path Ω) (t x : ℝ) (f : ℝ → ℝ) (ω : Ω) :=
  tilt a ε (u t ω x) * Z (X t ω) x f

def amount (P : Measure Ω) (a ε : ℝ) (u : Density Ω) (X : Path Ω) (t x : ℝ) (f : ℝ → ℝ) :=
  ∫ ω, weightedZ a ε u X t x f ω ∂P

def approxZ (L δ : ℝ) (u : Density Ω) (X : Path Ω) (t x : ℝ) (f : ℝ → ℝ) (ω : Ω) :=
  L * exp (-(L*u t ω x)) * factor δ (u t ω x) * Z (X t ω) x f

omit [IsProbabilityMeasure P] in
lemma regular_Z (S : Solution N μ X u) (ht : 0 ≤ t) (hf : Data f) (x) :
    Measurable (fun ω => Z (X t ω) x f) :=
  (transform_meas (center_data hf x).meas (center_data hf x).nn).comp
    ((S.adapted _ ht).mono (ℱ.le _) le_rfl)

lemma weighted_int (S : Solution N μ X u) (ht : 0 ≤ t) (hf : Data f) (x)
    (hε : 0 < ε) : Integrable (weightedZ a ε u X t x f) P := by
  have hm := S.predictable.sample t x
  have hm' := regular_Z S ht hf x
  apply Integrable.of_bound (C := 1) (by unfold weightedZ tilt bump; fun_prop)
  filter_upwards with ω
  have he := tilt_bd a hε (S.nonneg t ω x)
  have hh := Z_bd (X t ω) x hf
  rw [weightedZ,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.1 hh.1.le)]
  exact (mul_le_of_le_one_left hh.1.le he.2).trans hh.2

lemma approx_lim (S : Solution N μ X u) (ht : 0 ≤ t) (hf : Data f) (x) (hε : 0 < ε) :
    Tendsto (fun n => ∫ ω, approxZ (pulse a ε) (mesh n) u X t x f ω ∂P)
      atTop (𝓝 (amount P a ε u X t x f)) := by
  have hm := S.predictable.sample t x
  have hm' := regular_Z S ht hf x
  have hL := pulse_pos a hε
  let L := pulse a ε
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · unfold approxZ factor; fun_prop
  · have hz := S.nonneg t ω x
    have hb := (factor_bd (mesh_pos n) hz).1
    have hh := Z_bd (X t ω) x hf
    have hp := mul_pos hL (exp_pos (-(L*u t ω x)))
    rw [approxZ,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hp.le hb.1) hh.1.le)]
    refine (mul_le_of_le_one_left hh.1.le ?_).trans hh.2
    apply (mul_le_mul_of_nonneg_left hb.2 hp.le).trans
    rw [mul_right_comm]
    exact (tilt_bd a hε hz).2
  · have h := ((factor_lim (S.nonneg t ω x)).const_mul (L*exp (-(L*u t ω x)))).mul_const
      (Z (X t ω) x f)
    rw [mul_right_comm (L) (exp _)] at h
    exact h

lemma lap_int (S : Solution N μ X u) (ht : 0 ≤ t) (hf : Data f) (hL : 0 ≤ L) (x) :
    Integrable (fun ω => exp (-(L*u t ω x))*Z (X t ω) x f) P := by
  have hm := S.predictable.sample t x
  have hm' := regular_Z S ht hf x
  apply Integrable.of_bound (C := 1) (by fun_prop)
  filter_upwards with ω
  have hh := Z_bd (X t ω) x hf
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (exp_pos _) hh.1)]
  exact (mul_le_of_le_one_left hh.1.le (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hL (S.nonneg _ _ _))))
    ).trans hh.2

lemma approx_eq (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (H : Input a L f) (hc : Continuous f) (hδ : 0 < δ) :
    (∫ ω, approxZ L δ u X t x f ω ∂P) =
      L*((Z μ x (Y a L f t)-Z μ x (Y a (L+δ) f t))/δ) := by
  rw [← lap_joint S hd H hc,← lap_joint S hd (H.bump hδ.le) hc,
    ← integral_sub (lap_int S hd.1.le H.hf H.hL x)
      (lap_int S hd.1.le H.hf (H.bump hδ.le).hL x),
    ← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [approxZ,factor,add_mul,neg_add,exp_add]
  ring

end StableHeat.Mix
