import checks.GapRates
import checks.PointwiseScaledCost

/-! Equation (4.6) including integrability of all three spatial densities
and the bound on Π(F^(1/p)).  The constant in the reverse inequality
is independent of the solution, D and the clock. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def J (a D r : ℝ) (V f g : ℝ → ℝ) := r * ∫ y, rate a D V f g y
def Istar (a D r : ℝ) (V f g : ℝ → ℝ) := r * ∫ y, star a D V f g y
def U (a r : ℝ) (V g : ℝ → ℝ) := r * pair g (source a V)
def PiD (D : ℝ) (V f g W : ℝ → ℝ) := (∫ y, excess V f g y * W y)/D
def potential (a r x y : ℝ) := StableHeat.F a ((y-x)/√r)^(1/p a)

lemma psi_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (D) :
    Integrable (psi a D V f g) :=
  (excess_int S (power_data hv (zero_le_one.trans ha.1.le))).1.div_const D

lemma potential_bound (ha : a ∈ Ioo (1:ℝ) 2) (r x y) :
    potential a r x y ∈ Icc 0 (p a) := by
  rw [potential,show 1/p a = a-1 by simp [p]]
  have hf := (spectral.1 a ha).positive
  refine ⟨rpow_nonneg (hf _).le _,?_⟩
  rw [F_eq ha]
  exact (rpow_le_rpow ((Shooting.canonical a ha).pos _).le
    ((Shooting.canonical a ha).le_center (Shooting.canonical_even ha) _)
    (sub_nonneg.mpr ha.1.le)).trans (Shooting.canonical a ha).w0_le

lemma scaled (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x y) :
    r * (infiniteTest a r x y)^(a-1) = potential a r x y := by
  rw [infiniteTest,potential,show 1/p a = a-1 by simp [p],
    factor_power ha.1 hr ((spectral.1 a ha).positive _).le,mul_div_cancel₀ _ hr.ne']

lemma pi_eq (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x D f g) :
    r * (∫ y, psi a D (infiniteTest a r x) f g y) =
      PiD D (infiniteTest a r x) f g (potential a r x) := by
  rw [PiD,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [← scaled ha hr,psi,excess,excess,source,
    rpow_split ha.1 ((infinite_data ha hr x).nn y)]
  ring

lemma pi_bound (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    PiD D (infiniteTest a r x) f g (potential a r x) ∈ Icc 0 (p a) := by
  let V := infiniteTest a r x
  have hv := infinite_data ha hr x
  have he₁ := excess_int S hv
  have he₂ : ∀ᵐ y ∂volume, excess V f g y * potential a r x y ∈
      Icc 0 (excess V f g y * p a) := by
    filter_upwards [S.order] with y hy
    have hn : 0 ≤ excess V f g y := mul_nonneg (sub_nonneg.mpr hy) (hv.nn y)
    have hh := potential_bound ha r x y
    exact ⟨mul_nonneg hn hh.1,mul_le_mul_of_nonneg_left hh.2 hn⟩
  refine ⟨div_nonneg (integral_nonneg_of_ae (he₂.mono fun _ hy => hy.1)) hD.le,?_⟩
  rw [PiD,div_le_iff₀ hD]
  refine (integral_mono_of_nonneg (he₂.mono fun _ hy => hy.1) (he₁.1.mul_const (p a))
    (he₂.mono fun _ hy => hy.2)).trans_eq ?_
  rw [integral_mul_const,he₁.2,← he,mul_comm]

lemma J_nn (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hr : 0 ≤ r) : 0 ≤ J a D r V f g :=
  mul_nonneg hr (integral_nonneg_of_ae ((upper_ae S ha hv hD).mono fun _ hy => hy.1))

lemma forward_scaled (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    J a D r V f g ≤ costFactor a * Istar a D r V f g := by
  have hi : rate a D V f g ≤ᵐ[volume] fun y => costFactor a * star a D V f g y := by
    filter_upwards [S.order] with y hy
    exact scaled_rate ha hD (mul_nonneg (hv.nn y) (root_nonneg a (S.low.nn y)))
      (offset_nn (zero_lt_one.trans ha.1) (S.low.nn y) hy (hv.nn y))
  have he := integral_mono_ae (rate_int S ha hv hD)
    ((star_int S ha hv hD).const_mul (costFactor a)) hi
  rw [integral_const_mul] at he
  rw [J,Istar,mul_left_comm (costFactor a)]
  exact mul_le_mul_of_nonneg_left he hr

lemma forward_cost (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    J a D r V f g ≤ 16 * Istar a D r V f g := by
  refine (forward_scaled S ha hv hD hr).trans (mul_le_mul_of_nonneg_right
    (costFactor_bound ha).2 (mul_nonneg hr (integral_nonneg_of_ae ?_)))
  filter_upwards [S.order] with y hy
  exact rpow_nonneg (div_nonneg (offset_nn (zero_lt_one.trans ha.1) (S.low.nn y) hy
    (hv.nn y)) hD.le) _

lemma reverse_cost (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (hu : D ≤ 1) (hr : 0 ≤ r) :
    Istar a D r V f g ≤ comparison a * J a D r V f g + r * (∫ y, psi a D V f g y) := by
  have hi := (rate_int S ha hv hD).const_mul (comparison a)
  have hj := psi_int S ha hv D
  have he := integral_mono_ae (star_int S ha hv hD) (hi.add hj)
    (S.order.mono fun y hy => point ha (S.low.nn y) hy (hv.nn y) hD hu)
  rw [integral_add' hi hj,integral_const_mul] at he
  rw [Istar,J,mul_left_comm (comparison a),← mul_add]
  exact mul_le_mul_of_nonneg_left he hr

/-- Exact rates for the profile in the text. -/
theorem gcost (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    let B := PiD D V f g (potential a r x)
    Integrable (rate a D V f g) ∧ Integrable (star a D V f g) ∧
      B ∈ Icc 0 (p a) ∧ J a D r V f g ∈ Icc 0 (16 * Istar a D r V f g) ∧
        (D ≤ 1 → Istar a D r V f g ≤ (comparison a + 1) * (J a D r V f g + B)) := by
  have hv := infinite_data ha hr x
  have hb := pi_bound S ha hr he hD
  have hn := J_nn S ha hv hD hr.le
  refine ⟨rate_int S ha hv hD,star_int S ha hv hD,hb,
    ⟨hn,forward_cost S ha hv hD hr.le⟩,fun hu => ?_⟩
  have h₁ := reverse_cost S ha hv hD hu hr.le
  rw [pi_eq ha hr] at h₁
  linarith only [h₁,hn,mul_nonneg (pos ha).le hb.1]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.forward_scaled
#print axioms StableHeat.Growth.Sampling.gcost

