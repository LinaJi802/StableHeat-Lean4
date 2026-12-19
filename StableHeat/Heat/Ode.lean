import StableHeat.Heat.Differentiation

/-! From a stationary ODE with a Gaussian bound to the parabolic equation. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Topology Filter

variable {f d W b b' : ℝ → ℝ} {l : ℝ} {u F G : SpaceTime}

lemma Trajectory.replace (h : Trajectory u F)
    (he : ∀ r > 0, ∀ x, F r x = G r x) : Trajectory u G := by
  have eq (r) (hr : 0 < r) : F r = G r := funext (he r hr)
  refine ⟨h.toStrip,fun r hr => by rw [← eq _ hr]; exact h.source _ hr,h.ac,?_⟩
  intro s t hs hst x
  filter_upwards [h.diff hs hst x,ae_restrict_mem measurableSet_Ioo] with r hd hr
  rw [back,← eq _ (hs.trans hr.1)]
  exact hd

def Stationary (f W : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ S : Shape f, ∀ z, z*S.D z + S.L z = 2*(W z-l)*f z

lemma stationary_of_bounds (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, HasDerivAt d (2*(W x-l)*f x - x*d x) x)
    (hc : Form.Bounded W) (hp : ∀ x, 0 < f x)
    {C B k : ℝ} (hC : 0 < C) (hk : 0 < k) (hB : 0 ≤ B)
    (h : ∀ x, f x ≤ C * exp (-k*x^2)) (hb : ∀ x, |d x| ≤ (|x|+B)*f x) :
    Stationary f W l := by
  have cf := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cw := hc.continuous
  refine ⟨⟨d,fun x => 2*(W x-l)*f x - x*d x,hf,hd,by fun_prop,?_⟩,fun x => ?_⟩
  · let R := C/k
    let D := C+R+B*C
    let A := R + B*(C+R)
    let H := 2*(W 0+|l|)*C + A
    refine ⟨max (max C D) (max A H),hC.le.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
    intro x
    have h₀ := hp x
    have h₁ : f x ≤ C := (h x).trans
      (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _))))
    have h₂ : x^2 * f x ≤ R := by
      have h₃ := h x
      rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h₃
      unfold R
      rw [le_div_iff₀ hk]
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (k*x^2)) h₀.le]
    have h₃ : |x| * f x ≤ C+R := by
      have h₄ : |x| ≤ 1 + x^2 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
      linarith [mul_le_mul_of_nonneg_right h₄ h₀.le]
    have hD : |d x| ≤ D := by
      unfold D
      linarith [hb x,mul_le_mul_of_nonneg_left h₁ hB]
    have hA : |x*d x| ≤ A := by
      unfold A
      rw [abs_mul]
      have e := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg x)
      have e' := mul_le_mul_of_nonneg_left h₃ hB
      nlinarith only [e,e',h₂,congrArg (fun r => r*f x) (sq_abs x)]
    have hH : |2*(W x-l)*f x - x*d x| ≤ H := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos h₀,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hw := (abs_sub (W x) l).trans (add_le_add (hc.bound x) le_rfl)
      have e := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)
      exact add_le_add (mul_le_mul e h₁ h₀.le ((by positivity : 0 ≤ 2*|W x-l|).trans e)) hA
    rw [abs_of_pos h₀]
    exact ⟨h₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
      hD.trans ((le_max_right _ _).trans (le_max_left _ _)),
      hH.trans ((le_max_right _ _).trans (le_max_right _ _)),
      hA.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · dsimp
    ring

lemma Stationary.evolve (h : Stationary f W l) (hb : Amplitude b b') :
    Trajectory (fun r x => b r * f (x/√r))
      (fun r x => (b' r - (W (x/√r)-l)/r*b r) * f (x/√r)) := by
  obtain ⟨S,e⟩ := h
  apply (S.similarity hb).replace
  intro r _ x
  rw [e]
  ring

lemma Stationary.pure (h : Stationary f W l) (B : ℝ) :
    Trajectory (fun r x => B*r^(-l) * f (x/√r)) (fun r x =>
      -(W (x/√r)/r * (B*r^(-l) * f (x/√r)))) := by
  apply (h.evolve (power_amplitude B (-l))).replace
  intro r _ x
  ring

lemma Stationary.boosted (h : Stationary f W l) (B C r : ℝ) :
    Trajectory (fun t x => B*t^(-l)*exp (C*(1-t^(-r))) * f (x/√t))
      (fun t x => (C*r*t^(-r-1) - W (x/√t)/t) *
        (B*t^(-l)*exp (C*(1-t^(-r))) * f (x/√t))) := by
  apply (h.evolve (boosted_amplitude B (-l) C r)).replace
  intro t _ x
  ring

end StableHeat.Heat
