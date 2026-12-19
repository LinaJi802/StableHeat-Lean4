import checks.ClockedFee

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {w : Ω} {h : ℝ} {f g : ℝ → ℝ}

omit m in
lemma band_nn (s : ℝ) (τ : Ω → ℝ) (h : ∀ q, 0 ≤ D q) (q : Ω × Mark) :
    0 ≤ onBand s τ D q := by
  unfold onBand paidUntil after
  split
  · split
    · exact h q
    exact le_rfl
  exact le_rfl

omit m in
lemma FeeOn.sections (hF : FeeOn w a h t u v D f) (hh : 0 < h) (ht : 0 ≤ t)
    (hs : τ w = age h t v) :
    ∀ᵐ r ∂volume, Integrable (Quadratic.panel (onBand (age h t u) τ D) (w,r)) (marks a) := by
  have hi := age_ae hh ht (p := fun r => Integrable (Quadratic.panel D (w,r)) (marks a))
    (hF.panel.mono fun _ hr => hr.1)
  rw [ae_restrict_iff' measurableSet_Ioc] at hi
  filter_upwards [hi] with r hr
  unfold Quadratic.panel at hr ⊢
  by_cases h₁ : r ≤ age h t v
  · by_cases h₀ : age h t u < r
    · simpa only [onBand,paidUntil,after,hs,ite_eq_left h₁,ite_eq_left h₀] using
        (hr ⟨h₀,h₁⟩)
    simp [onBand,paidUntil,after,hs,h₁,h₀]
  simp [onBand,paidUntil,hs,h₁]

lemma FeeOn.receipt (hF : FeeOn w a h t u v D f) (hh : 0 < h) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hs : τ w = age h t v) (hc : Cutoff ℱ t τ)
    (hm : Measurable (onBand (age h t u) τ D)) (hn : ∀ q, 0 ≤ D q) :
    Integrable (fun p => onBand (age h t u) τ D (w,p)) (ticks a 0 t) ∧
    (∫ p, onBand (age h t u) τ D (w,p) ∂ticks a 0 t) = ∫ r in Ioc u v, f r := by
  have h₁ : Measurable (fun p => onBand (age h t u) τ D (w,p)) := hm.comp ((measurable_const (a := w)).prodMk (measurable_id' (α := Mark)))
  have hi : Integrable (fun p => onBand (age h t u) τ D (w,p)) (ticks a 0 t) := by
    unfold ticks
    rw [integrable_prod_iff h₁.aestronglyMeasurable]
    refine ⟨ae_restrict_of_ae (hF.sections hh ht hs),?_⟩
    simp only [Real.norm_of_nonneg (band_nn _ _ hn _)]
    change Integrable (fun r => pace a (onBand (age h t u) τ D) (w,r))
      (volume.restrict (Ioc (0:ℝ) t))
    rw [pace_band,hs]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hF.physics hh ht).1).integrableOn
  refine ⟨hi,?_⟩
  have he : (∫ p, onBand (age h t u) τ D (w,p) ∂ticks a 0 t) =
      debit a t (paidUntil τ (after (age h t u) D)) w := integral_prod _ hi
  rw [he,debit_cut hc,hs]
  exact hF.amount hh ht hu

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.band_nn
#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.sections
#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.receipt

