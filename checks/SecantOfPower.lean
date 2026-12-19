import checks.StoppedGain

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}

/-- First variation of the joint Lévy exponent when the first test
function is the constant k. -/
def powerSlope (a k x y V : ℝ) :=
  ((k*root a x + V*root a y)^a - (V*root a y)^a)/k

def powerRate (a x y V : ℝ) := a * (V*root a y)^(a-1)*root a x

lemma powerSlope_limit (ha : 1 < a) (x y V) :
    Tendsto (fun k => powerSlope a k x y V) (𝓝[>] 0) (𝓝 (powerRate a x y V)) := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (root a x)).add_const (V*root a y)).rpow_const
    (Or.inr ha.le)
  have hh := h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  simp only [zero_mul,zero_add,one_mul,smul_eq_mul] at hh
  unfold powerSlope powerRate
  simp only [div_eq_inv_mul]
  rw [show a * (V*root a y)^(a-1)*root a x = root a x*a*(V*root a y)^(a-1) by ring]
  exact hh

lemma slope_cap (ha : 1 < a) (hk : k ∈ Ioc (0:ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k*x+y)^a-y^a)/k ∈ Icc 0 ((x+y)^a) := by
  have hp := zero_lt_one.trans ha
  have hs := (convexOn_rpow ha.le).2 (show x+y ∈ Ici (0:ℝ) from add_nonneg hx hy)
    (show y ∈ Ici (0:ℝ) from hy) hk.1.le (sub_nonneg.mpr hk.2) (by ring)
  simp only [smul_eq_mul] at hs
  rw [show k*(x+y)+(1-k)*y = k*x+y by ring] at hs
  have he := rpow_le_rpow hy (le_add_of_nonneg_left (mul_nonneg hk.1.le hx)) hp.le
  refine ⟨div_nonneg (sub_nonneg.mpr he) hk.1.le,(div_le_iff₀ hk.1).mpr ?_⟩
  linarith only [hs,mul_nonneg hk.1.le (rpow_nonneg hy a)]

lemma powerSlope_bound (ha : 1 < a) (hk : k ∈ Ioc (0:ℝ) 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hV : V ∈ Icc 0 C) :
    powerSlope a k x y V ∈ Icc 0 ((1+C)^a*x) := by
  have hp := zero_lt_one.trans ha
  have hy' := root_nonneg a hy
  have hx := root_nonneg a (hy.trans hxy)
  have hv := mul_nonneg hV.1 hy'
  have hh := slope_cap ha hk hx hv
  have h₁ : root a x + V*root a y ≤ (1+C)*root a x := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul hV.2 (root_order hp hy hxy) hy' (hV.1.trans hV.2))
  have h₂ := rpow_le_rpow (add_nonneg hx hv) h₁ hp.le
  rw [mul_rpow (add_nonneg zero_le_one (hV.1.trans hV.2)) hx,root_pow hp (hy.trans hxy)] at h₂
  exact ⟨hh.1,hh.2.trans h₂⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.powerSlope_limit
#print axioms StableHeat.Growth.Dyadic.slope_cap
#print axioms StableHeat.Growth.Dyadic.powerSlope_bound

