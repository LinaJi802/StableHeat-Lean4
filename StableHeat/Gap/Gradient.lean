import StableHeat.Gap.MehlerKernel

/-! One-step dissipation controls the full Sobolev energy of the smoothed function. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


def davg (q b : ℝ) (f : ℝ → ℝ) (x : ℝ) := q/√b * first q b f x

lemma ratio_integrable (hb : 0 < b) (hi : MemLp f 2 m) (q x : ℝ) :
    Integrable (fun y => ratio q b x y * f y) m := by
  apply ((hi.integrable (by norm_num)).norm.const_mul (1/√b * exp (|x|^2/2))).mono'
    ((show Measurable (ratio q b x) from by unfold ratio; fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (ratio _ _ _ _),abs_of_nonneg (ratio_nn _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (ratio_bd q y hb le_rfl) (norm_nonneg _)

lemma near_bound (x : ℝ) : {z : ℝ | |z| ≤ |x|+1} ∈ 𝓝 x :=
  ((continuous_abs.continuousAt (x := x)).eventually (ge_mem_nhds (show |x| < |x|+1 by linarith)))

lemma avg_deriv (hb : 0 < b) (he : q^2 + b = 1) (hf : Measurable f)
    (hi : MemLp f 2 m) (x) : HasDerivAt (avg q b f) (davg q b f x) x := by
  have e : avg q b f = fun z => ∫ y, ratio q b z y * f y ∂m :=
    funext fun _ => (ratio_int hb he hf _).symm
  rw [e,davg,← slope_int hb he hf]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun z y => ratio q b z y * f y) (F' := fun z y => slope q b z y * f y)
    (near_bound x) (.of_forall fun z => (ratio_integrable hb hi q z).aestronglyMeasurable)
    (ratio_integrable hb hi q x)
    (by unfold slope ratio; fun_prop)
    (.of_forall fun y _ hz => major_bd hb hz q f y)
    (major_int hi q b (|x|+1))
    (.of_forall fun y z _ => (ratio_deriv hb he z y).mul_const (f y))).2

lemma davg_cont (hb : 0 < b) (he : q^2 + b = 1) (hf : Measurable f)
    (hi : MemLp f 2 m) : Continuous (davg q b f) := by
  rw [show davg q b f = fun z => ∫ y, slope q b z y * f y ∂m from
    funext fun _ => (slope_int hb he hf _).symm]
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (F := fun z y => slope q b z y * f y)
    (.of_forall fun _ => by unfold slope ratio; fun_prop) ?_ (major_int hi q b (|x|+1))
    (.of_forall fun y => by unfold slope ratio; fun_prop)
  filter_upwards [near_bound x] with z hz
  exact .of_forall (major_bd hb hz q f)

theorem dissipation (hq : 0 < q) (hb : 0 < b) (he : q^2+b = 1)
    (hf : Measurable f) (hi : MemLp f 2 m) :
    H1 (avg q b f) (davg q b f) ∧
    normSq (avg q b f) + b/q^2 * normSq (davg q b f) ≤ normSq f := by
  obtain ⟨h,hm,hu⟩ := average_mass hb.le he hf hi
  have hd := avg_deriv hb he hf hi
  have hc := davg_cont hb he hf hi
  have cf := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ha : MemLp (avg q b f) 2 m := by
    apply (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
    apply hm.mono_nonneg (cf.pow 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    filter_upwards [h] with x hx
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hx
  have h₀ : ∀ᵐ x ∂m, avg q b f x ^ 2 + b/q^2*davg q b f x^2 ≤ avg q b (fun y => f y^2) x := by
    filter_upwards [h] with x hx
    rw [davg,mul_pow,div_pow,sq_sqrt hb.le,← mul_assoc (b/q^2),
      show b/q^2*(q^2/b) = 1 by field_simp,one_mul]
    exact hx
  have hv : MemLp (davg q b f) 2 m := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    apply (hm.const_mul (q^2/b)).mono_nonneg
      (hc.pow 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    filter_upwards [h₀] with x hx
    have e := (le_add_of_nonneg_left (sq_nonneg _)).trans hx
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
    rw [Pi.pow_apply,div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [e]
  refine ⟨⟨ha,hv,weak_of_ac (ac_C1 hd hc) (.of_forall hd)⟩,?_⟩
  rw [normSq,normSq,← integral_const_mul,← integral_add (square_int ha)
    ((square_int hv).const_mul (b/q^2)),← hu]
  exact integral_mono_ae ((square_int ha).add ((square_int hv).const_mul _)) hm h₀

end StableHeat.Gap

