import StableHeat.Poisson.Limit

/-!
# Compensated stochastic integrals on a finite time interval

We use the graph closure of the elementary integral. The integrand
topology is controlled by κ(|x|) (quadratic near zero and linear at
infinity), the output topology by L¹. Both limits are expressed with
dominated representatives, i.e. one can use a summable subsequence.
The common sample space and common Poisson measure remain explicit.
-/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F : Field Ω} {X : Ω → ℝ} {positive : Prop}

structure Approx (N : Noise a P ℱ) (positive : Prop) (s t : ℝ) (F : Field Ω) (X : Ω → ℝ) where
  H : ℕ → Field Ω
  Y : ℕ → Ω → ℝ
  V : ℕ → Ω → ℝ
  simple : ∀ n, Elementary N positive t s (H n) (Y n) (V n)
  fieldLimit : ∀ᵐ u ∂P.prod (intensity a),
    Tendsto (fun n => H n u.1 u.2) atTop (𝓝 (F u.1 u.2))
  fieldDom : ∃ B, Integrable B (P.prod (intensity a)) ∧
    ∀ n, ∀ᵐ u ∂P.prod (intensity a), κ |H n u.1 u.2| ≤ B u
  limit : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))
  dom : ∃ B, Integrable B P ∧ ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ B ω

def IsIntegral (N : Noise a P ℱ) (positive : Prop) (s t : ℝ) (F : Field Ω) (X : Ω → ℝ) :=
  Nonempty (Approx N positive s t F X)

lemma zero (N : Noise a P ℱ) (positive : Prop) (s t : ℝ) :
    IsIntegral N positive s t (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨⟨fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => .zero _,
    ae_of_all _ fun _ => tendsto_const_nhds,⟨fun _ => 0,integrable_zero _ _ _,?_⟩,
    ae_of_all _ fun _ => tendsto_const_nhds,⟨fun _ => 0,integrable_zero _ _ _,?_⟩⟩⟩
  · simp
  · simp

variable [IsProbabilityMeasure P]

lemma Approx.cost_limit (h : Approx N positive s t F X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h.V n ω) atTop (𝓝 (action (intensity a) (F ω))) := by
  obtain ⟨B,hB,hb⟩ := h.fieldDom
  filter_upwards [hB.prod_right_ae,Measure.ae_ae_of_ae_prod h.fieldLimit,
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hb)] with ω hi hp hd
  have e (n) := ((h.simple n).properties ω).2.2.2
  simp_rw [← e,action]
  apply tendsto_integral_of_dominated_convergence (fun p => B (ω,p))
    (fun n => ((h.simple n).properties ω).2.2.1.aestronglyMeasurable) hi
  · exact fun n => hd.mono fun p hh => by
      rw [Real.norm_eq_abs,abs_of_nonneg (κ_nn _)]
      exact hh n
  · filter_upwards [hp] with p hl
    exact (show Continuous (fun z : ℝ => κ |z|) by unfold κ; fun_prop).continuousAt.tendsto.comp hl

theorem IsIntegral.centered (h : IsIntegral N positive s t F X) :
    Integrable X P ∧ ∀ A, MeasurableSet[ℱ s] A → (∫ ω in A, X ω ∂P) = 0 := by
  obtain ⟨h⟩ := h
  obtain ⟨B,hB,hb⟩ := h.dom
  have hi n := (h.simple n).centered.1.aestronglyMeasurable
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hi h.limit,
    hasFiniteIntegral_of_dominated_convergence hB.hasFiniteIntegral hb h.limit⟩,
    fun A hA => ?_⟩
  have hl := tendsto_integral_of_dominated_convergence (μ := P.restrict A) B
    (fun n => (hi n).restrict) hB.integrableOn
    (fun n => ae_restrict_of_ae (hb n)) (ae_restrict_of_ae h.limit)
  symm
  simpa only [fun n => (h.simple n).centered.2 A hA,tendsto_const_nhds_iff] using hl

open Elementary in
theorem IsIntegral.exponential (h : IsIntegral N positive s t F X) (hp : positive)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ᵐ ω ∂P, action (intensity a) (F ω) ≤ K) :
    UnitMean P (ℱ s) (fun ω => exp (-X ω - action (intensity a) (F ω))) := by
  obtain ⟨h⟩ := h
  choose G Z W hz hw he using fun n => (h.simple n).truncate (K := K+1) (by linarith)
  refine UnitMean.of_limit (Y := fun n => density (Z n) (W n))
    (fun n => (hz n).exponential hp) (fun _ => (exp_pos _).le) ?_
    (fun n => (hz n).moment hp (hw n))
  filter_upwards [h.limit,h.cost_limit,ha] with ω hy hv hb
  apply (hy.neg.sub hv).rexp.congr'
  filter_upwards [hv.eventually_le_const (show action (intensity a) (F ω) < K+1
    by linarith only [hb])] with n hn
  obtain ⟨h₁,h₂⟩ := he n ω hn
  simp only [density,h₁,h₂]

end StableHeat.Poisson
