import checks.CutoffDerivative

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Backward survival factor and its product with χ. -/

def fade (a C b u v : ℝ) := survival a C b (u-v)
def fadeRate (a C b u v : ℝ) := lossRate a C b (u-v)*fade a C b u v

lemma fade_scalar (hc : 0 < C) (hb : 0 < b) (hst : s ≤ t) (htu : t ≤ z) (a) :
    Scalar s t (fade a C b z) (fadeRate a C b z) := by
  let F := fun v => denom a C b (z-v)
  have hf : ContDiff ℝ 1 F := by unfold F denom; fun_prop
  have hp (v) (hv : v ∈ uIcc s t) : 0 < F v := by
    rw [uIcc_of_le hst] at hv
    exact zero_lt_one.trans_le (denom_ge hc hb (sub_nonneg.mpr (hv.2.trans htu)) a)
  have hg : ContDiffOn ℝ 1 (fun v => log (F v)) (uIcc s t) :=
    hf.contDiffOn.log (fun v hv => (hp v hv).ne')
  have hh : ContDiffOn ℝ 1 (fun v => exp (log (F v)*(-exponent a))) (uIcc s t) :=
    (hg.mul contDiffOn_const).exp
  refine ⟨hh.absolutelyContinuousOnInterval.congr (fun v hv => ?_),?_⟩
  · have he := hp v hv
    dsimp only
    rw [← rpow_def_of_pos he]
    rw [uIcc_of_le hst] at hv
    exact (survival_eq hc hb (sub_nonneg.mpr (hv.2.trans htu)) a).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have h₁ := survival_deriv hc hb (sub_pos.mpr (hv.2.trans_le htu)) a
  have h₂ : HasDerivAt (fun x : ℝ => z-x) (-1) v := by
    simpa using (hasDerivAt_id' v).const_sub z
  have h₃ := h₁.comp v h₂
  simp only [Function.comp_def,mul_neg_one,neg_mul,neg_neg] at h₃
  exact h₃

def weightAt (a C b u s : ℝ) (j : ℝ → ℝ) (v : ℝ) :=
  fade a C b u v * chi (price a b) s j v

def weightRate (a C b u s : ℝ) (j : ℝ → ℝ) (v : ℝ) :=
  fadeRate a C b u v * chi (price a b) s j v +
  fade a C b u v * chiRate (price a b) s j v

theorem weight_scalar {j : ℝ → ℝ} (hc : 0 < C) (hb : 1 < b) (hst : s ≤ t) (htu : t ≤ z)
    (hi : IntegrableOn j (Ioc s t)) (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) (a) :
    Scalar s t (weightAt a C b z s j) (weightRate a C b z s j) :=
  (fade_scalar hc (zero_lt_one.trans hb) hst htu a).mul
    (chi_scalar (price_pos hb _) hst hi hn)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.fade_scalar
#print axioms StableHeat.Growth.Sampling.weight_scalar

