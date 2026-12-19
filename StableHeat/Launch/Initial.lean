import StableHeat.Launch.Window
import StableHeat.Force.Range

/-! Translating initial spatial control to bounds on the score. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {S ξ : ℝ}

structure Prepared (a R z h ξ : ℝ) (μ η : State) : Prop where
  high : mass μ-mass η ≤ 2*z*h^p a
  near : z*h^p a/R ≤ difference μ η (window 2 h ξ)
  low : eval η (window (1/32) h ξ) ≤ R*h^p a

def upperSize (a : ℝ) := 1+2*2^p a*StableHeat.F a 0
def lowerSize (a R : ℝ) := (γ a)^p a*exp (-2)/R
def background (a R D : ℝ) := 2^p a*(D+1)*exp 1*R
def seed (a R D : ℝ) := exp (-background a R D) * (lowerSize a R/(1+upperSize a))

lemma upper_ge (ha : a ∈ Ioo (1:ℝ) 2) : 1 ≤ upperSize a := by
  have hh := (spectral.1 a ha).positive 0
  exact le_add_of_nonneg_right (by positivity)
lemma upper_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < upperSize a := zero_lt_one.trans_le (upper_ge ha)
lemma lower_pos (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < R) : 0 < lowerSize a R :=
  div_pos (mul_pos (rpow_pos_of_pos (gamma_pos ha) _) (exp_pos _)) hr
lemma seed_pos (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < R) (D) : 0 < seed a R D :=
  mul_pos (exp_pos _) (div_pos (lower_pos ha hr) (add_pos zero_lt_one (upper_pos ha)))

lemma Focus.from_below (U : Focus S h ξ T x) (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (y) :
    (γ a)^p a*exp (-2)*h^(-p a)*window 2 h ξ y ≤ cone a T x S y := by
  have hg := gamma_pos ha
  have he := (mul_le_mul_of_nonneg_left (U.lower_window hh y)
    (rpow_nonneg hg.le (p a))).trans ((spectral.1 a ha).lower_bound _)
  have hu := mul_le_mul (U.power ha hh).1 he
    (mul_nonneg (rpow_nonneg hg.le _) (mul_nonneg (exp_pos _).le (window_pos _ _ _ _).le))
      (rpow_nonneg (U.time_pos hh).le _)
  rw [cone,infiniteTest]
  linarith only [hu]

lemma Prepared.lower (J : Prepared a R z h ξ μ η) (U : Focus S h ξ T x)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    lowerSize a R*z ≤ difference μ η (cone a T x S) := by
  let m := (μ : Measure ℝ) - (η : Measure ℝ)
  have hi := (window_data (by norm_num : (0:ℝ) ≤ 2) h ξ).toBB
  have hf := (infinite_data ha (U.time_pos hh) x).toBB
  have he := J.near
  have hg := gamma_pos ha
  rw [difference_integral ho hi] at he
  have hc : 0 ≤ γ a^p a*exp (-2)*h^(-p a) := by positivity
  have hu := mul_le_mul_of_nonneg_left he hc
  rw [← integral_const_mul] at hu
  rw [cone,difference_integral ho hf]
  refine le_trans ?_ (hu.trans (integral_mono
    ((hi.integrable (μ := m)).const_mul _) (hf.integrable (μ := m)) (U.from_below ha hh)))
  rw [lowerSize,show ∀ c : ℝ, c*h^(-p a)*(z*h^p a/R) =
    c/R*z*(h^(-p a)*h^p a) from fun _ => by ring,negative_cancel hh,mul_one]

lemma Prepared.upper (J : Prepared a R z h ξ μ η) (U : Focus S h ξ T x)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    difference μ η (cone a T x S) ≤ (upperSize a-1)*z := by
  have hf := (infinite_data ha (U.time_pos hh) x).toBB
  have he := pole_max ha (sub_pos.mp (U.time_pos hh)) x
  have hc := (spectral.1 a ha).positive 0
  refine (diff_bound ho hf (fun y => (he y).trans
    (mul_le_mul_of_nonneg_right (U.power ha hh).2 hc.le))).trans
    ((mul_le_mul_of_nonneg_left J.high (by positivity)).trans_eq ?_)
  rw [upperSize]
  linarith only [congrArg (fun w => 2*2^p a*StableHeat.F a 0*z*w) (negative_cancel hh (p a))]

end StableHeat.Growth
