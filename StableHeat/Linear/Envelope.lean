import StableHeat.Linear.Derivatives
import StableHeat.Linear.Killing

/-!
# A supersolution for the perturbed linear problem

A faster-decaying-in-time Gaussian absorbs the initial tail. The
ground-state term only has to control the error on a compact spatial set.
-/
noncomputable section
namespace StableHeat.Linear
open Set Real Filter Topology Heat Shooting Heat.ClassicalHeat
variable {V : ℝ → ℝ} {l r d B C D K t : ℝ} (G : Ground V l)

def E (d x : ℝ) := exp (-d*x^2)
def β (d : ℝ) := d - 2*d^2
def A (D k C r t : ℝ) := D*t^k*exp (C*(1-t^(-r)))

lemma E_le (hd : 0 ≤ d) (x : ℝ) : E d x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _))

lemma dE (d x : ℝ) : HasDerivAt (E d) (2*(-d)*x*E d x) x := dexp_quad _ _

lemma ddE (d x : ℝ) :
    HasDerivAt (fun z => 2*(-d)*z*E d z) ((4*d^2*x^2-2*d)*E d x) x := by
  apply (((hasDerivAt_id' x).const_mul (2*(-d))).mul (dE d x)).congr_deriv
  ring

lemma tail_absorb (hd : 0 < d) (hd' : d < 1/2) (r : ℝ) :
    ∃ K > (0:ℝ), ∀ z, (l+1/2+r-d-β d*z^2)*E d z ≤ K*G.H z := by
  let b := l+1/2+r-d
  have hβ : 0 < β d := by unfold β; nlinarith
  let f := fun z => (b-β d*z^2)*E d z/G.H z
  have h : Continuous f := by
    apply Continuous.div _ (continuous_iff_continuousAt.mpr fun z => (G.dH z).continuousAt)
      (fun z => (G.H_pos z).ne')
    unfold E
    fun_prop
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop (b/β d)))).exists
  have hq := (div_lt_iff₀' hβ).mp hR'
  obtain ⟨K,hK,hk⟩ := bound_on (s := -R) (t := R) h.continuousOn
  refine ⟨K+1,by linarith,fun z => ?_⟩
  rcases le_total |z| R with hz | hz
  · exact (div_le_iff₀ (G.H_pos z)).mp
      (((le_abs_self _).trans (hk z (abs_le.mp hz))).trans (by linarith))
  have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR (abs_nonneg z)).mpr hz) hβ.le
  rw [sq_abs] at h₂
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hq.le.trans h₂))
    (exp_pos _).le).trans (mul_nonneg (by linarith) (G.H_pos z).le)

def envelope (D C r d : ℝ) (t x : ℝ) :=
  A D (-(l+1/2)) C r t * G.H (x/√t) + A D (-(l+1/2)-r) C r t * E d (x/√t)

def classical (he : Function.Even V) (D C r d : ℝ) :
    ClassicalHeat 1 (envelope G D C r d) :=
  (profile (boosted_amplitude D (-(l+1/2)) C r) G.dH (G.ddH he)).add
    (profile (boosted_amplitude D (-(l+1/2)-r) C r) (dE d) (ddE d))

lemma splitA (ht : 0 < t) (D C b r : ℝ) :
    A D (-b-r) C r t = A D (-b) C r t * t^(-r) := by
  unfold A
  rw [sub_eq_add_neg,rpow_add ht]
  ring

lemma envelope_eq (ht : 0 < t) (D C r d x : ℝ) :
    envelope G D C r d t x = A D (-(l+1/2)) C r t * (G.H (x/√t)+t^(-r)*E d (x/√t)) := by
  rw [envelope,splitA ht]
  ring

lemma nonneg (ht : 0 < t) (hD : 0 ≤ D) (C r d x : ℝ) : 0 ≤ envelope G D C r d t x := by
  rw [envelope_eq G ht]
  have h := G.H_pos (x/√t)
  unfold A E
  positivity

lemma initial (hD : 0 ≤ D) (C r d x : ℝ) : D * E d x ≤ envelope G D C r d 1 x := by
  simp only [envelope,A,sqrt_one,div_one,one_rpow,mul_one,sub_self,mul_zero,exp_zero]
  exact le_add_of_nonneg_left (mul_nonneg hD (G.H_pos x).le)

theorem bounded (hr : 0 < r) (hd : 0 < d) (hC : 0 < C) :
    ∃ M > 0, ∀ D ≥ 0, ∀ t ≥ 1, ∀ x, envelope G D C r d t x ≤ M*D*t^(-(l+1/2)) := by
  obtain ⟨R,hR,h⟩ := G.gaussian (d := 1/3) (by norm_num) (by norm_num)
  refine ⟨exp C*(R+1),by positivity,fun D hD t ht x => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have hu : G.H (x/√t) ≤ R := (h _).trans
    (mul_le_of_le_one_right hR.le (E_le (by norm_num : (0:ℝ) ≤ 1/3) _))
  have hv : t^(-r)*E d (x/√t) ≤ 1 :=
    (mul_le_of_le_one_right (rpow_nonneg hp.le _) (E_le hd.le _)).trans
      (rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hr.le))
  have ha : A D (-(l+1/2)) C r t ≤ D*t^(-(l+1/2))*exp C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    linarith only [mul_pos hC (rpow_pos_of_pos hp (-r))]
  rw [envelope_eq G hp]
  apply (mul_le_mul ha (add_le_add hu hv)
    (add_nonneg (G.H_pos _).le (mul_nonneg (rpow_nonneg hp.le _) (exp_pos _).le))
    (by positivity)).trans_eq
  ring

end StableHeat.Linear
