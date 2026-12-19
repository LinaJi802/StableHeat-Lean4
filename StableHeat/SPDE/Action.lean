import StableHeat.SPDE.Mass
import StableHeat.SPDE.Exponential

/-! Identification of the predictable integral in the exponent. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a B s t : ℝ} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ} {φ : ℝ → ℝ}

def compensator (a : ℝ) (X : Path Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ)
    (s t : ℝ) (ω : Ω) :=
  ∫ r in Ioc (min s (σ ω)) (min t (σ ω)), eval (X r ω) (fun y => φ y ^ a)

lemma Predictable.space (h : Predictable ℱ u) (s ω) : Measurable (u s ω) :=
  h.comp (show @Measurable ℝ ((ℝ × Ω) × ℝ) inferInstance ((pred ℱ).prod inferInstance)
    (fun y => ((s,ω),y)) from measurable_prodMk_left)

lemma compensator_bound (ha : 0 ≤ a) (h : Test φ) (hp : ∀ y, 0 ≤ φ y)
    (hb : 0 ≤ B) (hf : ∀ y, φ y ≤ B) (hs : 0 ≤ s)
    (hl : Localization P ℱ X τ) (hw : ∀ᵐ ω ∂P, IsCadlag (fun t => X (max t 0) ω))
    (n : ℕ) (t) : ∀ᵐ ω ∂P, compensator a X φ (τ n) s t ω ≤ B^a*n := by
  filter_upwards [hw,hl.control n] with ω hc hd
  have h₀ := le_min hs (hl.bounds n ω).1
  have h₁ := (control_part hc h₀ (min_le_right t (τ n ω))).trans hd
  have hi := (along_mass hc h₀ (min t (τ n ω))).const_mul (B^a)
  have hg (y) : |φ y ^ a| ≤ B^a := by
    rw [abs_of_nonneg (rpow_nonneg (hp y) _)]
    exact rpow_le_rpow (hp y) (hf y) ha
  have hj := along (eval_continuous (h.1.continuous.rpow_const fun _ => .inr ha) hg)
    hc h₀ (min t (τ n ω))
  refine (integral_mono hj hi fun _ => (le_abs_self _).trans (bound_eval _ hg)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hb _)

lemma mark_action (ha : a ∈ Ioo (1:ℝ) 2) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∫ z, κ |v*w^(1/a)*z| ∂nu a = w*v^a := by
  rw [mul_comm w,← Levy.cancels ha hv hw]
  apply integral_congr_ae
  filter_upwards [Levy.ae_pos a] with z hz
  simp only [abs_of_nonneg (mul_nonneg (mul_nonneg hv (rpow_nonneg hw _)) hz.le),κ]

variable [IsProbabilityMeasure P]

theorem Segment.action_eq (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    {σ : Ω → ℝ} (hσ : ∀ ω, 0 ≤ σ ω) (hs : 0 ≤ s)
    (hp : ∀ y, 0 ≤ φ y) {I : Ω → ℝ} {b : Prop}
    (hi : IsIntegral N b s t (integrand a u φ σ s t) I) :
    (fun ω => action (intensity a) (integrand a u φ σ s t ω)) =ᵐ[P]
      compensator a X φ σ s t := by
  filter_upwards [hi.cost,Measure.ae_ae_of_ae_prod h.represents] with ω hw hrep
  let f := fun p => κ |integrand a u φ σ s t ω p|
  let D := Ioc (min s (σ ω)) (min t (σ ω))
  let g := fun r => eval (X r ω) (fun y => φ y ^ a)
  have hD : D ⊆ Ioi 0 := fun r hr => (le_min hs (hσ ω)).trans_lt hr.1
  change (∫ p, f p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) = ∫ r in D, g r
  change Integrable f ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) at hw
  rw [integral_prod _ hw,← Measure.restrict_restrict_of_subset hD,
    ← integral_indicator (show MeasurableSet D from measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards [hw.prod_right_ae,hrep] with r hr he
  rw [integral_prod _ hr]
  by_cases ht : r ∈ D
  · rw [indicator_of_mem ht]
    specialize he (ht.2.trans (min_le_left _ _))
    change (X r ω : Measure ℝ) = _ at he
    unfold g eval
    rw [he,integral_withDensity_eq_integral_toReal_smul
      (h.predictable.space _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [f,integrand,ite_eq_left (show r ∈ Ioc _ _ from ht),
      ENNReal.toReal_ofReal (h.nonneg _ _ _),smul_eq_mul]
    exact mark_action ha (hp _) (h.nonneg _ _ _)
  · rw [indicator_of_notMem ht]
    simp only [f,integrand,ite_eq_right (show r ∉ Ioc _ _ from ht),abs_zero,κ_zero,integral_zero]

end StableHeat.SPDE
