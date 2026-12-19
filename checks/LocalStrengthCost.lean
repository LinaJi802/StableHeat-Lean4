import checks.PowerEnvelope

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

def priceConstant (a : ℝ) := a * ((2 * Form.Z)^(a-1) + 1)
def pointPrice (a L C : ℝ) :=
  powerPrice ((1-a)/2) (priceConstant a * L^(a-1)) (priceConstant a * C^(a-1))
def pointPrimitive (a L C : ℝ) :=
  powerPrimitive ((1-a)/2) (priceConstant a * L^(a-1)) (priceConstant a * C^(a-1))

lemma priceConstant_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < priceConstant a := by
  have := Form.Z_pos
  have := zero_lt_one.trans ha.1
  unfold priceConstant
  positivity

lemma pointPrice_eq (a L C s : ℝ) :
    pointPrice a L C s =
      priceConstant a * (L^(a-1) * s^((1-a)/2) + C^(a-1)) := by
  unfold pointPrice powerPrice
  ring

lemma point_budget (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 ≤ C) :
    Budget (pointPrimitive a L C) (pointPrice a L C) :=
  price_budget (by linarith [ha.2])
    (mul_nonneg (priceConstant_pos ha).le (rpow_nonneg hL _))
    (mul_nonneg (priceConstant_pos ha).le (rpow_nonneg hc _))

lemma point_power (hL : 0 ≤ L) (hs : 0 < s) (a : ℝ) :
    (2 * L * (Form.Z / √s))^(a-1) =
      (2 * Form.Z)^(a-1) * (L^(a-1) * s^((1-a)/2)) := by
  have hz := Form.Z_pos
  rw [show 2 * L * (Form.Z / √s) = (2 * Form.Z) * (L * (√s)⁻¹) by ring,
    mul_rpow (by positivity) (by positivity),mul_rpow hL (by positivity),
    inv_rpow (by positivity),sqrt_eq_rpow,← rpow_mul hs.le,
    ← rpow_neg hs.le,show -(1/2 * (a-1)) = (1-a)/2 by ring]

lemma Input.source_budget (H : Input a l f) (hL : l ≤ 2*L)
    (hb : ∀ z, |f z| ≤ C) (hs : 0 < s) (x) :
    a * (Y a l f s x)^(a-1) ≤ pointPrice a L C s := by
  have h₀ := H.hL
  have hp : 0 ≤ L := by linarith
  have hz := Form.Z_pos
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have ha := zero_lt_one.trans H.ha.1
  have hj := sub_nonneg.mpr H.ha.1.le
  have he := (H.le hs x).trans (add_le_add
    (mul_le_mul hL (K_bound hs x) (K_pos hs x).le (by positivity))
    ((le_abs_self _).trans (P_bound hb s x)))
  refine (mul_le_mul_of_nonneg_left ((rpow_le_rpow (H.nn hs x) he hj).trans
    (rpow_add_le_add_rpow (by positivity) hc hj
      (show a-1 ≤ 1 by linarith [H.ha.2]))) ha.le).trans ?_
  rw [point_power hp hs,pointPrice_eq,priceConstant,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

end StableHeat.Mix

#print axioms StableHeat.Mix.priceConstant_pos
#print axioms StableHeat.Mix.pointPrice_eq
#print axioms StableHeat.Mix.point_budget
#print axioms StableHeat.Mix.point_power
#print axioms StableHeat.Mix.Input.source_budget

