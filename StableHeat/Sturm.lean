import StableHeat.Profile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Weighted Sturm comparison

We only use the ODE, positivity, the Neumann boundary condition, and the
finite Gaussian energy of a classical ground state. A weighted Wronskian
replaces integration by parts across the two joins of a piecewise test.
-/
noncomputable section
namespace StableHeat
open Set Real Filter MeasureTheory Topology

def weight (x : ℝ) := exp (-(x^2)/2)

def energy (g v : ℝ → ℝ) (x : ℝ) := weight x * (g x ^ 2 + v x ^ 2)

def wr (f u g v : ℝ → ℝ) (x : ℝ) := weight x * (u x * g x - f x * v x)

theorem weight_pos (x : ℝ) : 0 < weight x := exp_pos _

theorem weight_deriv (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
  refine (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).congr_deriv ?_
  unfold weight
  norm_num
  ring

/-- If a Wronskian stays above a fixed level, that level is nonpositive. -/
theorem wr_bound {f u g v : ℝ → ℝ} {b A : ℝ}
    (hf : IntegrableOn (energy f u) (Ici 0))
    (hg : IntegrableOn (energy g v) (Ici 0))
    (hb : 0 ≤ b) (h : ∀ x ≥ b, A ≤ wr f u g v x) : A ≤ 0 := by
  by_contra! ha
  have hi : IntegrableOn (fun _ => A) (Ici b) := by
    refine Integrable.mono'
      (IntegrableOn.mono_set (IntegrableOn.add hf hg) (Ici_subset_Ici.mpr hb))
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs, abs_of_pos ha]
    apply (h x hx).trans
    simp only [Pi.add_apply, energy, wr, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (u x - g x), sq_nonneg (f x + v x),
        sq_nonneg (u x), sq_nonneg (g x), sq_nonneg (f x), sq_nonneg (v x)])
      (weight_pos x).le
  simpa [Real.volume_Ici, ha.ne'] using ((integrableOn_const_iff (by finiteness)).mp hi)

structure OdeOn (s : Set ℝ) (W : ℝ → ℝ) (l : ℝ) (g v : ℝ → ℝ) : Prop where
  dg : ∀ x ∈ s, HasDerivWithinAt g (v x) s x
  dv : ∀ x ∈ s, HasDerivWithinAt v (x*v x + 2*(W x-l)*g x) s x

/-- Half-line data of an even classical ground state. -/
structure Mode (W : ℝ → ℝ) (l : ℝ) where
  g : ℝ → ℝ
  v : ℝ → ℝ
  pos : ∀ x ≥ 0, 0 < g x
  flat : v 0 = 0
  eqn : OdeOn (Ici 0) W l g v
  finite : IntegrableOn (energy g v) (Ici 0)

namespace OdeOn
variable {s t : Set ℝ} {W V f u g v : ℝ → ℝ} {l m : ℝ}

lemma mono (h : OdeOn s W l f u) (ht : t ⊆ s) : OdeOn t W l f u :=
  ⟨fun x hx => (h.dg x (ht hx)).mono ht, fun x hx => (h.dv x (ht hx)).mono ht⟩

lemma continuous (h : OdeOn s W l f u) : ContinuousOn f s :=
  fun x hx => (h.dg x hx).continuousWithinAt

lemma dwr (h : OdeOn s W l f u) (k : OdeOn s V m g v) (x : ℝ) (hx : x ∈ s) :
    HasDerivWithinAt (wr f u g v)
      (2 * weight x * f x * g x * ((W x-l)-(V x-m))) s x := by
  refine ((weight_deriv x).hasDerivWithinAt.mul
    (((h.dv x hx).mul (k.dg x hx)).sub ((h.dg x hx).mul (k.dv x hx)))).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

lemma wr_nondecreasing (h : OdeOn s W l f u) (k : OdeOn s V m g v)
    {a b : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ s)
    (hp : ∀ x ∈ Ioo a b, 0 ≤ f x * g x * ((W x-l)-(V x-m))) :
    wr f u g v a ≤ wr f u g v b := by
  refine inc_of_hasDeriv hab (fun x hx => ((h.dwr k x (hs hx)).mono hs).continuousWithinAt) ?_
  intro x hx
  refine ⟨_, (h.dwr k x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs), ?_⟩
  simpa only [mul_assoc] using mul_nonneg
    (mul_pos (by norm_num : (0:ℝ)<2) (weight_pos x)).le (hp x hx)

lemma wr_strict (h : OdeOn s W l f u) (k : OdeOn s V m g v)
    {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ s)
    (hp : ∀ x ∈ Ioo a b, 0 < f x * g x * ((W x-l)-(V x-m))) :
    wr f u g v a < wr f u g v b := by
  refine strictInc_of_hasDeriv hab (fun x hx => ((h.dwr k x (hs hx)).mono hs).continuousWithinAt) ?_
  intro x hx
  refine ⟨_, (h.dwr k x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs), ?_⟩
  simpa only [mul_assoc] using mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
    (weight_pos x)) (hp x hx)
end OdeOn

namespace Mode
variable {W V : ℝ → ℝ} {l m : ℝ}
theorem comparison (P : Mode W l) (Q : Mode V m) {r : ℝ}
    (h : ∀ x ≥ 0, V x + r < W x) : m + r < l := by
  by_contra! he
  have e (x) (hx : 0 < x) :
      0 < P.g x * Q.g x * ((W x-l)-(V x-m)) :=
    mul_pos (mul_pos (P.pos x hx.le) (Q.pos x hx.le)) (by linarith [h x hx.le])
  have h0 : wr P.g P.v Q.g Q.v 0 = 0 := by simp [wr,P.flat,Q.flat]
  have h1 := P.eqn.wr_strict Q.eqn zero_lt_one Icc_subset_Ici_self (fun x hx => e x hx.1)
  have h2 := wr_bound P.finite Q.finite zero_le_one
    (A := wr P.g P.v Q.g Q.v 1) (fun x hx =>
      P.eqn.wr_nondecreasing Q.eqn hx (fun y hy => zero_le_one.trans hy.1)
        (fun y hy => (e y (zero_lt_one.trans hy.1)).le))
  linarith

theorem lt (P : Mode W l) (Q : Mode V m) (h : ∀ x ≥ 0, V x < W x) : m < l := by
  simpa using (P.comparison Q (r := 0) (by simpa using h))

theorem stability (P : Mode W l) (Q : Mode V m) {ε : ℝ} (h : ∀ x ≥ 0, |W x - V x| < ε) :
    |l-m| < ε := by
  have h₁ := P.comparison Q (r := -ε) fun x hx => by linarith [(abs_lt.mp (h x hx)).1]
  have h₂ := Q.comparison P (r := -ε) fun x hx => by linarith [(abs_lt.mp (h x hx)).2]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem unique (P : Mode W l) (Q : Mode W m) : l = m := by
  by_contra h
  have he := abs_pos.mpr (sub_ne_zero.mpr h)
  exact lt_irrefl _ (P.stability Q (ε := |l-m|) fun x _ => by simpa using he)

end Mode
end StableHeat
