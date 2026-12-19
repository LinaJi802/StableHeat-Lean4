import checks.ExponentialMoments

/-! Drift of log G at a fixed spatial point and the square integrability
of its compensated jumps. The coefficient b ranges over the entire
interval from 8/9 to 1. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def jump (D v x z : ℝ) := log (1+boost D x z) - v*z
def tilt (b D v x z : ℝ) := exp (-(v*z))*(1+b*boost D x z)
def drift (b D v x z : ℝ) :=
  tilt b D v x z * jump D v x z - exp (-(v*z))*(1+boost D x z) + 1
def remainder (b D v x z : ℝ) := exp (-(v*z)) * residual b (boost D x z)
def bracket (b D v x z : ℝ) := tilt b D v x z * (jump D v x z)^2

lemma split_drift (b D v x : ℝ) :
    drift b D v x = compensated v - (fun z => b * cross D v x z) + remainder b D v x := by
  funext z
  simp only [Pi.add_apply,Pi.sub_apply,drift,compensated,cross,tilt,jump,remainder,residual]
  ring

lemma remainder_bounds (hb : b ∈ Icc (8/9:ℝ) 1) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    remainder b D v x z ∈ Icc (7/18 * density D v x z) (logSquare (x/D*z)) := by
  have hw := boost_bound hD hx hz
  have hh := residual_bounds hb hw.1
  have he := (exp_pos (-(v*z))).le
  constructor
  · rw [remainder,density,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh.1 he
  · refine le_trans (mul_le_mul_of_nonneg_left hh.2 he) ?_
    exact (mul_le_of_le_one_left (logSquare_nn hw.1)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz)))).trans (logSquare_mono hw.1 hw.2)

lemma remainder_integral (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (remainder b D v x) (nu a) ∧
      (∫ z, remainder b D v x z ∂nu a) ∈ Icc (7/18 * costRate a D v x)
        ((x/D)^a * logConstant a) := by
  obtain ⟨hi,he⟩ := log_scaled ha (div_nonneg hx hD.le)
  have hm : Measurable (remainder b D v x) := by unfold remainder residual boost; fun_prop
  have hh := (Levy.ae_pos a).mono fun _ hz => remainder_bounds hb hD hv hx hz.le
  have hj : Integrable (remainder b D v x) (nu a) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [Levy.ae_pos a,hh] with z hz hw
    have hp := (mul_nonneg (by norm_num : 0 ≤ (7/18:ℝ))
      (density_bound hD hv hx hz.le).1).trans hw.1
    exact (Real.norm_of_nonneg hp).le.trans hw.2
  refine ⟨hj,?_,(integral_mono_ae hj hi (hh.mono fun _ h => h.2)).trans_eq he⟩
  rw [costRate,← integral_const_mul]
  exact integral_mono_ae ((density_int ha hD hv hx).const_mul _) hj (hh.mono fun _ h => h.1)

theorem local_drift (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (drift b D v x) (nu a) ∧
      (∫ z, drift b D v x z ∂nu a) =
        (a-1)*v^a - b * (∫ z, cross D v x z ∂nu a) + ∫ z, remainder b D v x z ∂nu a := by
  obtain ⟨hi,he⟩ := finite_drift ha hv
  have hj := (cross_integral ha hD hv hx).1.const_mul b
  have hk := (remainder_integral ha hb hD hv hx).1
  rw [split_drift,integral_add' (hi.sub hj) hk,integral_sub' hi hj,integral_const_mul,he]
  exact ⟨(hi.sub hj).add hk,rfl⟩

lemma bracket_point (hb : b ∈ Icc (8/9:ℝ) 1) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    bracket b D v x z ∈ Icc 0 (2*(logSquare (x/D*z)+pureMark v z+4*levyFirst v (x/D) z)) := by
  have hw := boost_bound hD hx hz
  have hh := hw.1
  have hn := mul_nonneg hv hz
  have hp := (exp_pos (-(v*z))).le
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb.1
  have hu := mul_le_of_le_one_left hh hb.2
  have ht : 0 ≤ tilt b D v x z := mul_nonneg hp (by positivity)
  have h₁ : tilt b D v x z * log (1+boost D x z)^2 ≤ logSquare (x/D*z) := by
    refine le_trans ?_ (logSquare_mono hh hw.2)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (by positivity : 0 ≤ 1+b*boost D x z)
        (exp_le_one_iff.mpr (neg_nonpos.mpr hn))).trans (add_le_add le_rfl hu)) (sq_nonneg _)
  have h₂ : tilt b D v x z * (v*z)^2 ≤ pureMark v z + 4*levyFirst v (x/D) z := by
    have ha' := mul_le_mul (hu.trans hw.2) (damped_square hn)
      (mul_nonneg hp (sq_nonneg _)) (hh.trans hw.2)
    unfold tilt pureMark levyFirst
    linarith only [ha']
  have h₃ : (jump D v x z)^2 ≤ 2*(log (1+boost D x z)^2 + (v*z)^2) := by
    unfold jump
    linarith only [sq_nonneg (log (1+boost D x z) + v*z)]
  exact ⟨mul_nonneg ht (sq_nonneg _),by
    rw [bracket]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ ht]⟩

theorem local_bracket (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Integrable (bracket b D v x) (nu a) ∧
      (∫ z, bracket b D v x z ∂nu a) ∈ Icc 0
        (2*((x/D)^a*logConstant a + a*(a-1)*v^a + 4*(a*v^(a-1)*(x/D)))) := by
  obtain ⟨hi,he⟩ := log_scaled ha (div_nonneg hx hD.le)
  obtain ⟨hj,hj'⟩ := pure_exact ha hv
  obtain ⟨hk,hk'⟩ := first ha hv (x/D)
  have hu := ((hi.add hj).add (hk.const_mul 4)).const_mul 2
  have hh := (Levy.ae_pos a).mono fun _ hz => bracket_point hb hD hv hx hz.le
  have hm : Measurable (bracket b D v x) := by unfold bracket tilt jump boost; fun_prop
  have hf := hu.mono' hm.aestronglyMeasurable (hh.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨hf,integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    (integral_mono_ae hf hu (hh.mono fun _ h => h.2)).trans_eq ?_⟩
  rw [integral_const_mul,integral_add' (hi.add hj) (hk.const_mul _),
    integral_add' hi hj,integral_const_mul,he,hj',hk']

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.local_drift
#print axioms StableHeat.Growth.Sampling.local_bracket

