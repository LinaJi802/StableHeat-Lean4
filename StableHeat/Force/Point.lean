import StableHeat.Force.Price

/-! An upper tangent estimate separates a small coefficient from an expensive jump. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma upper_tangent (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hx : v ≤ x) :
    x-v ≤ 2*(root a x)^(a-1)*(root a x-root a v) := by
  have hp := zero_lt_one.trans ha.1
  rcases (hv.trans hx).eq_or_lt with h|h
  · rw [← h,show v = 0 by linarith]; simp
  have hh := slope_concave (r := 1/a) ⟨by positivity,(div_lt_one hp).mpr ha.1⟩ hv hx le_rfl
  have hu : 0 ≤ (root a x)^(a-1) := rpow_nonneg (root_nonneg _ h.le) _
  have he : a*(root a x)^(a-1)*(1/a*x^(1/a-1)) = 1 := by
    rw [root,← rpow_mul h.le,mul_mul_mul_comm,mul_one_div_cancel hp.ne',one_mul,
      ← rpow_add h,show 1/a*(a-1)+(1/a-1)=0 by field_simp; ring,rpow_zero]
  refine le_trans (b := a*(root a x)^(a-1)*(root a x-root a v)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.2.le hu)
      (sub_nonneg.mpr (root_order hp hv hx)))
  have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le hu)
  rwa [← mul_assoc,he,one_mul] at ht

def rateFactor (a L : ℝ) := 2 * L^(1-a) / floorRate a

lemma rateFactor_pos (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) : 0 < rateFactor a L :=
  div_pos (by positivity) (floor_pos ha)

lemma costly (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hx : v ≤ x)
    (hy : 0 ≤ y) (hk : 1 ≤ k) (hL : 0 < L) (he : y ≤ L)
    (hh : L*root a x ≤ k*offset a x v y) :
    k*((x-v)*y) ≤ rateFactor a L * price a (7/8) k (base a v y) (offset a x v y) := by
  have hp := zero_lt_one.trans ha.1
  have hk' := zero_le_one.trans hk
  have hu := root_nonneg a hv
  have hj := root_order hp hv hx
  have hz := offset_nn hp hv hx hy
  have hh' := mul_nonneg hk' hz
  have h₁ : base a v y ≤ k*offset a x v y :=
    (mul_le_mul he hj hu hL.le).trans hh
  have h₂ := price_lower ha hk (mul_nonneg hy hu) hz h₁
  have h₃ := rpow_le_rpow (root_nonneg a (hv.trans hx))
    ((le_div_iff₀' hL).mpr hh) (sub_nonneg.mpr ha.1.le)
  rw [div_rpow hh' hL.le,div_eq_mul_inv,← rpow_neg hL.le,neg_sub] at h₃
  refine le_trans (b := 2*L^(1-a)*(k*offset a x v y)^a) ?_ ?_
  · rw [rpow_split ha.1 hh']
    have h₄ := mul_le_mul_of_nonneg_right h₃ hh'
    have h₅ := mul_le_mul_of_nonneg_left (upper_tangent ha hv hx) (mul_nonneg hk' hy)
    unfold offset at *
    linarith only [h₄,h₅]
  · have hp' := floor_pos ha
    rw [base,rateFactor,div_mul_eq_mul_div,le_div_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*L^(1-a) by positivity)]

lemma cheap (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hx : v ≤ x)
    (hy : 0 ≤ y) (hk : 1 ≤ k)
    (hh : k*offset a x v y ≤ L*root a x) : k*((x-v)*y) ≤ 2*L*x := by
  have h := mul_le_mul_of_nonneg_left (upper_tangent ha hv hx) (mul_nonneg (zero_le_one.trans hk) hy)
  have hp := root_nonneg a (hv.trans hx)
  have h₂ := mul_le_mul_of_nonneg_left hh (rpow_nonneg hp (a-1))
  have he := (rpow_split ha.1 hp).symm.trans (root_pow (zero_lt_one.trans ha.1) (hv.trans hx))
  unfold offset at *
  linarith only [h,h₂,congrArg (fun z => L*z) he]

end StableHeat.Growth
