import StableHeat.Heat.Deficit

/-!
# Proposition 2.3

The profile is the limit of the finite Dirac-source solutions of the mild
equation. The number Lambda is the infimum over the normalized weak
Sobolev domain, using Mathlib's standard Gaussian distribution.
-/
noncomputable section
namespace StableHeat
open Set Real MeasureTheory Filter Topology Heat Shooting
open Form (H1 m normSq cost)

variable {a : ℝ}

lemma Profile.C2 (P : Profile a) : ContDiff ℝ 2 P.F := by
  change ContDiff ℝ (1+1) P.F
  refine contDiff_succ_iff_deriv.mpr
    ⟨fun x => (P.dF x).differentiableAt,by simp,?_⟩
  rw [show deriv P.F = P.D from funext fun x => (P.dF x).deriv,contDiff_one_iff_deriv]
  refine ⟨fun x => (P.ode x).differentiableAt,?_⟩
  have cf := continuous_iff_continuousAt.mpr fun x => (P.dF x).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun x => (P.ode x).continuousAt
  rw [show deriv P.D = fun x => 2 * P.F x ^ a - 2 * p a * P.F x - x * P.D x from
    funext fun x => (P.ode x).deriv]
  exact ((continuous_const.mul (cf.rpow_const fun x => .inl (P.pos x).ne')).sub
    (continuous_const.mul cf)).sub (continuous_id'.mul cd)

theorem profile_equation (ha : a ∈ Ioo (1:ℝ) 2) (x) :
    1/2 * (deriv (deriv (F a)) x + x*deriv (F a) x) + F a x/(a-1) = F a x ^ a := by
  let P := canonical a ha
  rw [F_eq ha,show deriv (canonical a ha).F = P.D from funext fun y => (P.dF y).deriv,
    (P.ode x).deriv]
  change 1/2*(2*P.F x^a-2*p a*P.F x-x*P.D x+x*P.D x)+P.F x/(a-1) = P.F x^a
  unfold p
  ring

/-- A positive normalized classical eigenfunction realizing the least form
value. Every weak minimizer is proportional to it. -/
def SimpleGround (V : ℝ → ℝ) (l : ℝ) : Prop :=
  IsLeast (Form.values V) l ∧
  ∃ g v, H1 g v ∧ normSq g = 1 ∧ cost V g v = l ∧ (∀ x, 0 < g x) ∧
    (∀ x, HasDerivAt g (v x) x ∧ HasDerivAt v (x*v x + 2*(V x-l)*g x) x) ∧
    ∀ f w, H1 f w → normSq f = 1 → cost V f w = l →
      ∃ c : ℝ, f =ᵐ[m] (fun x => c*g x)

theorem ground_simple (ha : a ∈ Ioo (1:ℝ) 2) : SimpleGround (W a) (Lambda a) := by
  obtain ⟨G⟩ := Lambda_ground ha
  have hb : Form.Bounded (W a) := by
    rw [W_eq ha]
    exact Form.profile_bounded _ (canonical_even ha)
  have he : Function.Even (W a) := by
    rw [W_eq ha]
    exact (canonical a ha).W_even (canonical_even ha)
  exact ⟨G.least hb he,G.unit,G.dunit,G.unit_mem,G.unit_norm,G.unit_cost hb he,
    G.unit_pos,G.unit_classical he,fun _ _ h h₁ hc => G.simple hb he h h₁ hc⟩

theorem Lambda_bounds (ha : a ∈ Ioo (1:ℝ) 2) : γ a < Lambda a ∧ Lambda a < p a := by
  obtain ⟨G⟩ := Lambda_mode ha
  exact ⟨(canonical a ha).gamma_lt G,(canonical a ha).lt_p G⟩

theorem rates (ha : a ∈ Ioo (1:ℝ) 2) :
    0 < ρ a (Lambda a) ∧ ρ a (Lambda a) < 1/2 ∧ 0 < q a (Lambda a) ∧
    q a (Lambda a) < (a-1)/(3-a) ∧ (a-1)/(3-a) < a-1 :=
  exponent_bounds ha (Lambda_bounds ha).1 (Lambda_bounds ha).2

structure Spectral (a : ℝ) : Prop where
  scaling : ∀ L ≥ 0, ∀ t > 0, ∀ x, pointV a L t x =
    t^(-p a)*pointV a (L*t^γ a) 1 (x/√t)
  from_dirac : ∀ x, Tendsto (fun L : ℝ =>
    measureV a (ENNReal.ofReal L • Measure.dirac (0:ℝ)) 1 x) atTop (𝓝 (F a x))
  positive : ∀ x, 0 < F a x
  even : Function.Even (F a)
  decreasing : AntitoneOn (F a) (Ici 0)
  smooth : ContDiff ℝ 2 (F a)
  lower_bound : ∀ x, γ a ^ p a * exp (-(x^2)/2) ≤ F a x
  upper_bound : ∀ d : ℝ, 1/4 < d → d < 1/2 → ∃ C > 0, ∀ x, F a x ≤ C * exp (-d*x^2)
  ode : ∀ x, 1/2 * (deriv (deriv (F a)) x + x*deriv (F a) x) + F a x/(a-1) = F a x ^ a
  simple : SimpleGround (W a) (Lambda a)
  bounds : γ a < Lambda a ∧ Lambda a < p a
  exponents : 0 < ρ a (Lambda a) ∧ ρ a (Lambda a) < 1/2 ∧ 0 < q a (Lambda a) ∧
    q a (Lambda a) < (a-1)/(3-a) ∧ (a-1)/(3-a) < a-1
  deficit : ∀ d < (1/2:ℝ), ∃ C > 0, ∀ L > 0, ∀ x, 0 ≤ F a x - pointV a L 1 x ∧
    F a x - pointV a L 1 x ≤ C * L ^ (-q a (Lambda a)) * exp (-d*x^2)

/-- All assertions of Proposition 2.3, including the sharp deficit bound. -/
theorem spectral : (∀ a ∈ Ioo (1:ℝ) 2, Spectral a) ∧ ContinuousOn Lambda (Ioo 1 2) ∧
    StrictAntiOn Lambda (Ioo 1 2) := by
  refine ⟨?_,Lambda_continuous,Lambda_strict⟩
  intro a ha
  let P := canonical a ha
  refine ⟨fun _ hL _ ht => point_scaling ha hL ht,?_,?_,?_,?_,?_,?_,?_,
    profile_equation ha,ground_simple ha,Lambda_bounds ha,rates ha,
    fun _ hd => point_deficit ha hd⟩
  · intro x
    rw [F_eq ha]
    apply (P.point_limit (canonical_even ha) x).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [measureV_point a hL]
  · rw [F_eq ha]; exact P.pos
  · rw [F_eq ha]; exact canonical_even ha
  · rw [F_eq ha]; exact P.falling
  · rw [F_eq ha]; exact P.C2
  · rw [F_eq ha]; exact P.below
  · rw [F_eq ha]; exact P.above

end StableHeat
