import StableHeat.Both.Deterministic

/-! Exact correspondence between Gaussian averages in similarity
coordinates and heat averages of the two original densities. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Geometric Bands
open Heat (K K_rescale)
open scoped ENNReal
variable {a h k ε C : ℝ} {f g : ℝ → ℝ}

lemma rescaled_slice (a) (hh : 0 < h) (x) (hf : Slice f) : Slice (rescale a h x f) :=
  ⟨measurable_const.mul (hf.meas.comp (by fun_prop : Measurable fun z => x+√h*z)),
    fun _ => mul_nonneg (rpow_nonneg hh.le _) (hf.nn _),
    ((hf.int.comp_add_left x).comp_smul (sqrt_pos.mpr hh).ne').const_mul _⟩

lemma average (a) (hh : 0 < h) (x c f) :
    pair (rescale a h x f) (K c) = av (c*h) x f / h^γ a := by
  rw [av,pair,pair,Levy.affine_integral (sqrt_pos.mpr hh) x (fun y => f y*heatTest (c*h) x y),
    ← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [rescale,heatTest,add_sub_cancel_left,mul_comm c h,K_rescale hh.le,rpow_neg hh.le]
  have hp := sqrt_pos.mpr hh
  field_simp

lemma sum_eq (a) (hh : 0 < h) (x f g) :
    sum (rescale a h x f) (rescale a h x g) = A h x f g / h^γ a := by
  simp only [sum,bar,average a hh,one_mul,A,add_div]

lemma diff_eq (a) (hh : 0 < h) (x f g) :
    difference (rescale a h x f) (rescale a h x g) = D h x f g / h^γ a := by
  simp only [difference,bar,average a hh,one_mul,D,sub_div]

lemma wide_eq (a) (hh : 0 < h) (x f g) :
    wide (rescale a h x f) (rescale a h x g) = A (2*h) x f g / h^γ a := by
  simp only [wide,average a hh,A,add_div]

def cost (a k h x : ℝ) (f g : ℝ → ℝ) :=
  (h^γ a)^(-exponent a) * low (exponent a) (k*h^γ a) (A h x f g) +
  (h^γ a)⁻¹ * below (k*h^γ a) (A h x f g) (A (2*h) x f g)

lemma cost_nn (a k) (hh : 0 < h) (x) (hf : Slice f) (hg : Slice g) :
    0 ≤ cost a k h x f g :=
  add_nonneg (mul_nonneg (by positivity) (low_nn _ _ _))
    (mul_nonneg (by positivity) (below_nn _ _ (A_nn (by positivity) hf.nn hg.nn _)))

lemma cost_eq (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (x) (hf : Slice f) (hg : Slice g)
    (hk : A h x f g ≤ k*h^γ a) :
    err a (rescale a h x f) (rescale a h x g) = cost a k h x f g := by
  have hp := A_nn hh hf.nn hg.nn x
  rw [err,sum_eq _ hh,wide_eq _ hh,cost,low_eq (exponent_pos ha) hp hk,below,ite_eq_left hk,
    div_rpow hp (rpow_nonneg hh.le _),rpow_neg (rpow_nonneg hh.le _),div_eq_inv_mul,div_eq_inv_mul]

def cut (a k : ℝ) (f g : ℝ → ℝ) := below k (sum f g) (Wj a f g)

theorem physical (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hk : 0 < k) (he : 0 < ε) :
    ∃ C > 0, ∀ h > 0, ∀ x f g, Slice f → Slice g →
    ENNReal.ofReal (cut a k (rescale a h x f) (rescale a h x g)) ≤
      ENNReal.ofReal (ε * cost a k h x f g) +
        ENNReal.ofReal C * H E (rescale a h x f) (rescale a h x g) := by
  obtain ⟨B,hB,h⟩ := control ha E hk he
  refine ⟨B,hB,fun t ht x f g hf hg => ?_⟩
  unfold cut below
  split
  next hsum =>
    have hm := h _ _ (rescaled_slice a ht x hf) (rescaled_slice a ht x hg) hsum
    rw [sum_eq _ ht,div_le_iff₀ (rpow_pos_of_pos ht _)] at hsum
    rw [cost_eq ha ht x hf hg hsum] at hm
    exact hm
  next => simp

end StableHeat.Both
