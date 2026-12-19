import StableHeat.Form.Extension

/-!
# Ground state transform on finite intervals

The remainder is a square. Both endpoint terms in the integrated identity
have the same sign, so no cutoff or core assumption on weak derivatives
is needed.
-/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory
namespace Form
variable {f v V : ℝ → ℝ} {l : ℝ}

def excess (V : ℝ → ℝ) (l : ℝ) (f v : ℝ → ℝ) (x : ℝ) :=
  weight x * (integrand V f v x - l * f x ^ 2)

lemma excess_int (hV : Bounded V) (l : ℝ) (hf : MemLp f 2 m) (hv : MemLp v 2 m) :
    Integrable (excess V l f v) :=
  gaussian_integrable.mp <| (integrable_cost hV hf hv).sub
    (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).const_mul l)

lemma excess_eq (hV : Bounded V) (l : ℝ) (hf : MemLp f 2 m) (hv : MemLp v 2 m) :
    Z * (∫ x, excess V l f v x) = cost V f v - l * normSq f := by
  have hi := integrable_cost hV hf hv
  have hj : Integrable (fun x => f x ^ 2) m :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  unfold excess cost normSq
  rw [← gaussian_integral (fun x => integrand V f v x - l*f x^2),
    integral_sub hi (hj.const_mul l),integral_const_mul]

end Form
namespace Shooting.Ground
open Form

variable {V f v : ℝ → ℝ} {l : ℝ} (G : Ground V l)

def boundary (f : ℝ → ℝ) (x : ℝ) := (1/2:ℝ) * weight x * G.U x * (f x * f x)
def remainder (f v : ℝ → ℝ) (x : ℝ) := (1/2:ℝ) * weight x * (v x - G.U x * f x)^2

lemma boundary_ac (hV : Bounded V) (he : Function.Even V) (hf : LocalAC f) :
    LocalAC (G.boundary f) := by
  have hw : Continuous weight :=
    continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  have aw := ac_C1 weight_deriv (continuous_id'.neg.mul hw)
  have au := ac_C1 (G.dU he) ((continuous_const.mul (hV.continuous.sub continuous_const)).add
    ((continuous_id'.sub G.U_cont).mul G.U_cont))
  intro R hR
  exact (((aw R hR).const_mul (1/2:ℝ)).fun_mul (au R hR)).fun_mul
    ((hf R hR).fun_mul (hf R hR))

lemma boundary_derivative (he : Function.Even V) {x : ℝ} (hd : HasDerivAt f (v x) x) :
    HasDerivAt (G.boundary f) (excess V l f v x - G.remainder f v x) x := by
  apply ((((weight_deriv x).const_mul (1/2:ℝ)).mul (G.dU he x)).mul (hd.mul hd)).congr_deriv
  simp only [excess,integrand,remainder,Pi.mul_apply]
  ring

lemma boundary_ae (he : Function.Even V) (hd : ∀ᵐ x, HasDerivAt f (v x) x) :
    (fun x => excess V l f v x - deriv (G.boundary f) x) =ᵐ[volume] G.remainder f v := by
  filter_upwards [hd] with x hx
  rw [(G.boundary_derivative (v := v) he hx).deriv,sub_sub_cancel]

lemma remainder_nonneg (f v : ℝ → ℝ) (x : ℝ) : 0 ≤ G.remainder f v x :=
  mul_nonneg (mul_nonneg (by norm_num) (weight_pos x).le) (sq_nonneg _)

lemma boundary_nonneg (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ G.boundary f x - G.boundary f (-x) := by
  apply sub_nonneg.mpr
  unfold boundary
  rw [G.U_odd x]
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (weight_pos _).le)
      (neg_nonpos.mpr (G.U_nonneg x hx))) (mul_self_nonneg _)).trans
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (weight_pos _).le)
      (G.U_nonneg x hx)) (mul_self_nonneg _))

variable (hV : Bounded V) (he : Function.Even V) (hf : LocalAC f)
    (hd : ∀ᵐ x, HasDerivAt f (v x) x) (hi : Integrable (excess V l f v))
include hV he hf hd hi

lemma integrated {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (G.remainder f v) volume (-R) R ∧
    (∫ x in (-R)..R, excess V l f v x) =
    (∫ x in (-R)..R, G.remainder f v x) + (G.boundary f R - G.boundary f (-R)) := by
  have h := G.boundary_ac hV he hf R hR
  have hs := G.boundary_ae he hd
  refine ⟨(hi.intervalIntegrable.sub h.intervalIntegrable_deriv).congr_ae
    (ae_restrict_of_ae hs),?_⟩
  have r : (∫ x in (-R)..R, excess V l f v x - deriv (G.boundary f) x) =
      ∫ x in (-R)..R, G.remainder f v x :=
    intervalIntegral.integral_congr_ae (hs.mono fun _ e _ => e)
  rw [← r,intervalIntegral.integral_sub hi.intervalIntegrable h.intervalIntegrable_deriv,
    h.integral_deriv_eq_sub,sub_add_cancel]

include G in
theorem lower_bound : 0 ≤ ∫ x, excess V l f v x := by
  apply ge_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [id_eq,(G.integrated hV he hf hd hi hR).2]
  exact add_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun x _ =>
    G.remainder_nonneg f v x)) (G.boundary_nonneg f R hR)

lemma remainder_le {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (-R)..R, G.remainder f v x) ≤ ∫ x, excess V l f v x := by
  apply ge_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop R] with T hT
  obtain ⟨h₁,h₂⟩ := G.integrated hV he hf hd hi (hR.trans hT)
  rw [id_eq,h₂]
  exact (intervalIntegral.integral_mono_interval (neg_le_neg hT) (by linarith) hT
    (ae_of_all _ (G.remainder_nonneg f v)) h₁).trans
    (le_add_of_nonneg_right (G.boundary_nonneg _ _ (hR.trans hT)))

end Shooting.Ground
end StableHeat
