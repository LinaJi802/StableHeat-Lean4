import StableHeat.Gap.Gradient
import StableHeat.SPDE.Increment
import StableHeat.Heat.Amplitude
import StableHeat.Linear.Maximum

/-! The Gaussian spatial derivative of the heat semigroup, obtained
by dilation from the Mehler derivative. The singularity is r^(-1/2). -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


def gradient (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (√r)⁻¹ * ∫ y, y * f (x + √r*y) ∂m

def weightBound (B r : ℝ) := (√r)⁻¹ * ((∫ y : ℝ, |y| ∂m)*B)

lemma weight_nonneg (hB : 0 ≤ B) (r) : 0 ≤ weightBound B r := by
  unfold weightBound
  exact mul_nonneg (by positivity) (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hB)

lemma weight_int (B : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (weightBound B) (Ioc 0 T) := by
  have hi : IntegrableOn (fun r : ℝ => r^(-(1/2:ℝ))) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2:ℝ)))
  refine (hi.mul_const ((∫ y : ℝ, |y| ∂m)*B)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [weightBound,rpow_neg hr.1.le,sqrt_eq_rpow]

lemma gradient_bound (hb : ∀ x, |f x| ≤ B) (t x) :
    |gradient t f x| ≤ weightBound B t := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [gradient,abs_mul,abs_of_nonneg (show 0 ≤ (√t)⁻¹ by positivity),
    weightBound,← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (gaussian_id.abs.mul_const B) (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))

lemma gradient_meas {Ω : Type*} [MeasurableSpace Ω] {θ z : Ω → ℝ} {W : Ω → ℝ → ℝ}
    (ht : Measurable θ) (hz : Measurable z) (hW : Measurable (Function.uncurry W)) :
    Measurable (fun w => gradient (θ w) (W w) (z w)) := by
  refine ht.sqrt.inv.mul (param_integral (μ := m) (h := fun w y =>
    y * W w (z w + √(θ w)*y)) ?_)
  exact measurable_snd.mul (hW.comp (measurable_fst.prodMk ((hz.comp measurable_fst).add
    ((ht.comp measurable_fst).sqrt.mul measurable_snd))))

lemma heat_gradient (hf : BB f) (ht : 0 < t) :
    (∀ x, HasDerivAt (P t f) (gradient t f x) x) ∧ Continuous (gradient t f) := by
  let q := √(1/2:ℝ)
  let W := fun z => f (√t*(z/q))
  have hp : 0 < q := by unfold q; positivity
  have hs : 0 < √t := sqrt_pos_of_pos ht
  have hq : q^2+(1/2:ℝ) = 1 := by
    rw [show q^2 = 1/2 from sq_sqrt (by norm_num)]
    norm_num
  have hm : Measurable W := hf.meas.comp (by fun_prop : Measurable (fun z : ℝ => √t*(z/q)))
  obtain ⟨A,hA⟩ := hf.bound
  have hi : MemLp W 2 m := MemLp.of_bound hm.aestronglyMeasurable A
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact hA _)
  have he (x y : ℝ) : W (q*(x/√t) + √(1/2:ℝ)*y) = f (x + √t*y) := by
    change f (√t*((q*(x/√t)+q*y)/q)) = _
    congr 1
    field_simp
  have he₁ : P t f = fun x => Gap.avg q (1/2) W (x/√t) := by
    funext x
    simp only [Gap.avg,P,he]
  have he₂ : gradient t f = fun x => Gap.davg q (1/2) W (x/√t) * (1/√t) := by
    funext x
    simp only [Gap.davg,Gap.first,he,show q/√(1/2:ℝ) = 1 from div_self hp.ne',
      one_mul,one_div (√t),gradient,mul_comm (√t)⁻¹]
  rw [he₁,he₂]
  constructor
  · intro x
    have hd := (Gap.avg_deriv (by norm_num) hq hm hi (x/√t)).comp x
      ((hasDerivAt_id' x).div_const (√t))
    exact hd
  exact ((Gap.davg_cont (by norm_num) hq hm hi).comp (continuous_id'.div_const (√t))).mul
    continuous_const

lemma heat_follow (hf : BB f) (hg : BB g) (hd : ∀ x, HasDerivAt f (g x) x) (t x) :
    HasDerivAt (P t f) (P t g x) x := by
  obtain ⟨B,hB⟩ := hg.bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun z y => f (z + √t*y)) (F' := fun z y => g (z + √t*y)) univ_mem
    (.of_forall fun z => (hf.integral t z).aestronglyMeasurable)
    (hf.integral t x) (hg.integral t x).aestronglyMeasurable
    (.of_forall fun y z _ => by rw [Real.norm_eq_abs]; exact hB _)
    (integrable_const B) (.of_forall fun y z _ => by
      simpa only [Function.comp_def,mul_one] using!
        (hd (z+√t*y)).comp z ((hasDerivAt_id' z).add_const (√t*y)))).2

lemma gradient_follow (hf : BB f) (hg : BB g) (hd : ∀ x, HasDerivAt f (g x) x)
    (ht : 0 < t) : gradient t f = P t g :=
  funext fun x => ((heat_gradient hf ht).1 x).unique (heat_follow hf hg hd t x)

end StableHeat.Smoothing
