import StableHeat.Dynkin.Curve

/-! The test increment evaluated under the right-hand state on a cell.
The exact exponential secant is bounded even when the stop has been
removed. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {x y r s t T B : ℝ} {f g d e : Surface}

def slopeE (x y : ℝ) := exp (-x) * Mesh.sec (y-x)

lemma slopeE_mul (x y : ℝ) : slopeE x y * (y-x) = exp (-x) - exp (-y) := by
  rw [slopeE,mul_assoc,Mesh.sec_mul,mul_sub,mul_one,← exp_add]
  congr 2; ring

lemma slopeE_cont : Continuous (Function.uncurry slopeE) :=
  continuous_fst.neg.rexp.mul (Mesh.sec_cont.comp (continuous_snd.sub continuous_fst))

@[simp] lemma slopeE_refl (x) : slopeE x x = exp (-x) := by simp [slopeE]

lemma exp_difference (hx : 0 ≤ x) (hxy : x ≤ y) : exp (-x) - exp (-y) ≤ y-x := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(y-x))) (exp_pos (-x)).le
  rw [← exp_add,show -x + -(y-x) = -y by ring] at he
  linarith only [he,mul_le_of_le_one_left (sub_nonneg.mpr hxy)
    (exp_le_one_iff.mpr (neg_nonpos.mpr hx))]

lemma slopeE_bound (hx : 0 ≤ x) (hy : 0 ≤ y) : |slopeE x y| ≤ 1 := by
  rcases lt_trichotomy x y with h|h|h
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    rw [one_mul,← abs_of_pos (sub_pos.mpr h),← abs_mul,slopeE_mul,
      abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h.le))),abs_of_pos (sub_pos.mpr h)]
    exact exp_difference hx h.le
  · rw [h,slopeE_refl,abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr hy
  · have he : slopeE x y = slopeE y x := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h.ne)
      rw [slopeE_mul,← neg_sub x y,mul_neg,slopeE_mul]; ring
    rw [he]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    rw [one_mul,← abs_of_pos (sub_pos.mpr h),← abs_mul,slopeE_mul,
      abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h.le))),abs_of_pos (sub_pos.mpr h)]
    exact exp_difference hy h.le

def sumEval (f g : Surface) (s : ℝ) (Q R : State) := eval Q (f s) + eval R (g s)
def secant (f g : Surface) (s t : ℝ) (Q R : State) :=
  slopeE (sumEval f g s Q R) (sumEval f g t Q R)

lemma secant_bound (hf : Curve T f d) (hg : Curve T g e) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (Q R) : |secant f g s t Q R| ≤ 1 :=
  slopeE_bound (add_nonneg (eval_nn _ (hf.nonneg _ hs)) (eval_nn _ (hg.nonneg _ hs)))
    (add_nonneg (eval_nn _ (hf.nonneg _ ht)) (eval_nn _ (hg.nonneg _ ht)))

lemma temporal_value (hf : Curve T f d) (hg : Curve T g e) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) (Q R : State) :
    (∫ r in Ioc s t, secant f g s t Q R * sumEval d e r Q R) =
      obs (f s) (g s) Q R - obs (f t) (g t) Q R := by
  have hi := ((hf.time.eval_cont Q).mono (Icc_subset_Icc hs ht)).integrableOn_Icc
    (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have hj := ((hg.time.eval_cont R).mono (Icc_subset_Icc hs ht)).integrableOn_Icc
    (μ := volume) |>.mono_set Ioc_subset_Icc_self
  rw [integral_const_mul]
  unfold sumEval
  rw [integral_add hi hj,← hf.evolve s hs t ⟨hst,ht⟩,← hg.evolve s hs t ⟨hst,ht⟩,
    ← add_sub_add_comm,secant]
  exact slopeE_mul _ _

lemma secant_limit {q p : ℝ → State} (hf : Curve T f d) (hg : Curve T g e)
    (hq : Cad q) (hp : Cad p) (hs : 0 ≤ s) (ht : t ≤ T) (hr : r ∈ Ioc s t) :
    Tendsto (fun n => secant f g (cell n s t r).1 (cell n s t r).2
      (q (cell n s t r).2) (p (cell n s t r).2)) atTop
      (𝓝 (obs (f r) (g r) (q r) (p r))) := by
  obtain ⟨h₁,h₂⟩ := hf.cells_limit hq hs ht hr
  obtain ⟨h₃,h₄⟩ := hg.cells_limit hp hs ht hr
  have he := (slopeE_cont.tendsto _).comp ((h₁.add h₃).prodMk_nhds (h₂.add h₄))
  change Tendsto _ _ (𝓝 (slopeE (sumEval f g r (q r) (p r)) (sumEval f g r (q r) (p r)))) at he
  rw [slopeE_refl] at he
  exact he

end StableHeat.SPDE.Dynkin
