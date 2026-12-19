import checks.DiscardedMass

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The absolutely continuous discount and the drift of its product
with Π(f₀). We write the latter as exp(log Π), valid on the stopped
window since Π(f₀) ≥ 1. -/
variable {Y L' j g : ℝ → ℝ} {u M : ℝ}

def reduction (C s : ℝ) (j : ℝ → ℝ) (v : ℝ) := exp (-(C*debit s j v))
def reduced (C s : ℝ) (j L' : ℝ → ℝ) (v : ℝ) := reduction C s j v * exp (L' v)
def reducedDrift (C s : ℝ) (j L' g : ℝ → ℝ) (v : ℝ) :=
  (-C*reduction C s j v*consume j v)*exp (L' v) + reduction C s j v * g v

lemma reduction_scalar (hc : 0 ≤ C) (hst : s ≤ t)
    (hi : IntegrableOn j (Ioc s t)) (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) :
    Scalar s t (reduction C s j) (fun v => -C*reduction C s j v * consume j v) := by
  have hu (x : ℝ) (hx : 0 ≤ x) : |exp (-(C*x))| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hc hx)
  have H : Gauge (fun x => exp (-(C*x))) (fun x => -C*exp (-(C*x))) := by
    refine ⟨by fun_prop,by fun_prop,?_,⟨1,zero_le_one,hu⟩,⟨C,hc,?_⟩,
      Or.inr fun _ _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (exp_pos _).le⟩
    · intro x _
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul C).neg.exp
    · intro x hx
      rw [abs_mul,abs_neg,abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (hu _ hx)
  refine H.apply (Scalar.primitive (consumed_int hi) hst) hst (fun r hr => ?_)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hn]
    with v hv
  exact add_nonneg zero_le_one hv

lemma reduction_drift (hg : g v ≤ C*(1+j v)*exp (L' v)) (s) :
    reducedDrift C s j L' g v ≤ 0 := by
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ reduction C s j v from (exp_pos _).le)
  unfold reducedDrift consume
  linarith only [hh]

lemma reduction_start (C s j L') : reduced C s j L' s = exp (L' s) := by
  simp [reduced,reduction,debit]

lemma reduction_end (hc : 0 ≤ C) (hk : 0 < k) (h : 0 < chi k s j t) (L') :
    exp (L' t) ≤ exp (C*k) * reduced C s j L' t := by
  rw [reduced,reduction,← mul_assoc,← exp_add]
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_left (chi_positive hk h).le hc]))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.reduction_scalar
#print axioms StableHeat.Growth.Sampling.reduction_drift
#print axioms StableHeat.Growth.Sampling.reduction_end

