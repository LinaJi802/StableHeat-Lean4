import checks.GeneralStoppedEquation
import StableHeat.SPDE.Mass

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

/-- Localize by cumulative mass. Use Fatou in the cutoff radius and then
in the localization level, with no moment or uniqueness assumption. -/
lemma Weak.stopped_mass (he : Weak N d X u) (h : Paper.Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t)
    (hl : Localization P ℱ X τ) (n : ℕ) :
    Integrable (fun ω => mass (X (min t (τ n ω)) ω)) P ∧
    (∫ ω, mass (X (min t (τ n ω)) ω) ∂P) ≤ mass μ := by
  obtain ⟨C,hC,hc⟩ := cutoff_bound
  let R (k : ℕ) := (k:ℝ) + (C*n+1)
  have hR (k) : 0 < R k := by unfold R; positivity
  have hT : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let b (k : ℕ) := C*n/(R k)^2
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hT)
  have hsmall (k) : b k ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos (hR k))).mpr
    have hq : 1 ≤ R k := by
      unfold R
      linarith only [Nat.cast_nonneg (α := ℝ) k,mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)]
    exact (show C*n ≤ R k by unfold R; linarith [Nat.cast_nonneg (α := ℝ) k]).trans
      (by nlinarith)
  let I (k : ℕ) := innovation X (cutoff (R k)) (τ n) 0 t
  let Y (k : ℕ) (ω : Ω) := (eval μ (cutoff (R k)) + 1) + I k ω
  have hI k := (he.stopped h ha hd hl n (cutoff_test (hR k)) ht).centered
  have hi k : Integrable (Y k) P := (integrable_const _).add (hI k).1
  have key : ∀ᵐ ω ∂P, ∀ k, |Y k ω - (eval (X (min t (τ n ω)) ω) (cutoff (R k)) + 1)| ≤ b k := by
    filter_upwards [h.cadlag,h.initial,hl.control n] with ω hw hz hd
    intro k
    have h₀ := (hl.bounds n ω).1
    have h₁ := (control_part hw (s := 0) le_rfl (min_le_right t (τ n ω))).trans hd
    have h₂ := (drift_bound hw (cutoff_test (hR k)) le_rfl (min t (τ n ω)) (hc _ (hR k))).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
    unfold Y I innovation b
    rw [min_eq_left h₀,hz]
    convert h₂ using 1
    · rw [show ∀ x y z : ℝ, x+1+(y-x-z)-(y+1) = -z by intros; ring,abs_neg]
    · ring
  have hn k : 0 ≤ᵐ[P] Y k := by
    filter_upwards [key] with ω hw
    have h₁ := (abs_le.mp ((hw k).trans (hsmall k))).1
    change 0 ≤ Y k ω
    linarith only [h₁,eval_nn (X (min t (τ n ω)) ω) (cutoff_nn (R k))]
  have hy : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop
      (𝓝 (mass (X (min t (τ n ω)) ω)+1)) := by
    filter_upwards [key] with ω hw
    have hμ := (cutoff_limit (X (min t (τ n ω)) ω) hT hR).add_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hμ.sub hb)
      (by simpa only [add_zero] using hμ.add hb) ?_ ?_
    · exact fun k => by linarith only [(abs_le.mp (hw k)).1]
    · exact fun k => by linarith only [(abs_le.mp (hw k)).2]
  have heY k : (∫ ω, Y k ω ∂P) ≤ mass μ + 1 := by
    have e : (∫ ω, I k ω ∂P) = 0 := by
      simpa only [setIntegral_univ] using (hI k).2 univ MeasurableSet.univ
    unfold Y
    rw [integral_add (integrable_const _) (hI k).1,integral_const,
      probReal_univ,one_smul,e,add_zero]
    exact add_le_add (cutoff_eval_le μ _) le_rfl
  obtain ⟨hint,hm⟩ := fatou_bound hi hn hy heY
  have h' : Integrable (fun ω => mass (X (min t (τ n ω)) ω)) P := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using! hint.sub (integrable_const (1:ℝ))
  rw [integral_add h' (integrable_const _),integral_const,probReal_univ,one_smul] at hm
  exact ⟨h',by linarith only [hm]⟩

theorem Weak.mass_bound (he : Weak N d X u) (h : Paper.Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : 0 ≤ t) :
    Integrable (fun ω => mass (X t ω)) P ∧ (∫ ω, mass (X t ω) ∂P) ≤ mass μ := by
  let _ := N.complete
  obtain ⟨τ,hl⟩ := h.localization
  refine fatou_bound (Y := fun n ω => mass (X (min t (τ n ω)) ω))
    (fun n => (he.stopped_mass h ha hd ht hl n).1) (fun n => ae_of_all _ fun _ => mass_nn _)
    ?_ (fun n => (he.stopped_mass h ha hd ht hl n).2)
  filter_upwards [hl.exhaust] with ω hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
  rw [min_eq_left hn]

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Weak.stopped_mass
#print axioms StableHeat.Truncated.Weak.mass_bound

