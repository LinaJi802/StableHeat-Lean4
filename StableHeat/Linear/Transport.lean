import StableHeat.Heat.Affine
import StableHeat.Linear

/-! Transport the very same supersolution as in the classical estimate. -/
noncomputable section
namespace StableHeat.Linear
open Real Set MeasureTheory Topology Filter Heat Heat.ClassicalHeat Shooting
variable {V : ℝ → ℝ} {l d : ℝ} {f df ddf b db : ℝ → ℝ}

lemma shape_E (hd : 0 < d) : Nonempty (Shape (E d)) := by
  refine ⟨⟨_,_,dE d,ddE d,by unfold E; fun_prop,6*d+2,by positivity,fun x => ?_⟩⟩
  have hp : 0 < E d x := exp_pos _
  have he := E_le hd.le x
  have hu : d*x^2*E d x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (d*x^2)) hp.le
    rw [show exp (d*x^2)*E d x = 1 by
      rw [E,neg_mul,← exp_add,add_neg_cancel,exp_zero]] at h
    linarith
  have hv : d*|x| * E d x ≤ d+1 := by
    have hq : |x| ≤ 1+x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hd.le) hp.le
    linarith [mul_le_mul_of_nonneg_left he hd.le]
  have hh := mul_le_mul_of_nonneg_left hu hd.le
  have ht := mul_le_mul_of_nonneg_left he hd.le
  refine ⟨by rw [abs_of_pos hp]; linarith,?_,?_,?_⟩
  · simp only [abs_mul,abs_neg,abs_of_pos hd,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [abs_mul,abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*d^2*x^2),
      abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    linarith
  · rw [show x*(2*(-d)*x*E d x) = -(2*(d*x^2*E d x)) by ring,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(d*x^2*E d x))]
    linarith

lemma profile_transport (S : Shape f) (hb : Amplitude b db)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt df (ddf x) x) :
    Trajectory (fun t x => b t * f (x/√t)) (profile hb hf hg).residual := by
  have h₁ : S.D = df := funext fun x => (S.df _).unique (hf x)
  have h₂ : S.L = ddf := by
    have hh := S.dd
    rw [h₁] at hh
    exact funext fun x => (hh _).unique (hg x)
  apply (S.similarity hb).replace
  intro t _ x
  rw [profile_residual,h₁,h₂]
  ring

lemma transport (G : Ground V l) (hV : Form.Bounded V) (he : Function.Even V)
    (hd : 0 < d) (D C r : ℝ) :
    Trajectory (envelope G D C r d) (classical G he D C r d).residual := by
  obtain ⟨S,_⟩ := G.H_stationary hV he
  obtain ⟨R⟩ := shape_E hd
  have h := profile_transport S (boosted_amplitude D (-(l+1/2)) C r) G.dH (G.ddH he)
  have k := profile_transport R (boosted_amplitude D (-(l+1/2)-r) C r) (dE d) (ddE d)
  apply (h.add k).replace
  intro t _ x
  exact (residual_add _ _ _ _).symm

end StableHeat.Linear
