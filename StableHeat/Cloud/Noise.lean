import StableHeat.Cloud.Augment

/-! Transfer deterministic tests to completed probability spaces. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Topology Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ}

structure Raw (a : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ m) where
  N : Ω → Measure Mark
  support : ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, 0 < p.1 ∧ 0 < p.2.2
  adapted : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → Measurable[ℱ t] (raw N f)
  finite : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ᵐ ω ∂P, Integrable f (N ω)
  mean : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ A, MeasurableSet[ℱ s] A →
    (∫ ω in A, raw N f ω ∂P) = P.real A * ∫ p, f p ∂intensity a
  law : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ A, MeasurableSet[ℱ s] A →
    (∫ ω in A, exp (-raw N f ω) ∂P) =
      P.real A * exp (∫ p, exp (-f p)-1 ∂intensity a)

lemma augment_eq {A : Set (Aug P)} {X : Ω → ℝ} {C : ℝ}
    (hA : MeasurableSet[augment P ℱ s] A) (hm : Measurable X)
    (he : ∀ B, MeasurableSet[ℱ s] B → (∫ ω in B, X ω ∂P) = P.real B * C) :
    (∫ ω in A, X (forget P ω) ∂P.completion) = P.completion.real A * C := by
  obtain ⟨B,hB,hAB⟩ := augment_event P ℱ hA
  rw [setIntegral_congr_set hAB,completion_integral P hm (ℱ.le _ _ hB),he B hB,
    measureReal_def,measureReal_def,measure_congr hAB]
  rfl

def Raw.noise [ℱ.IsRightContinuous] (R : Raw a P ℱ) :
    Noise a P.completion (augment P ℱ) where
  N := R.N ∘ forget P
  usual := inferInstance
  complete := inferInstance
  support := R.support
  adapted := fun hs ht h => (R.adapted hs ht h).comp (augment_adapted P ℱ _)
  finite := fun hs ht h => R.finite hs ht h
  mean := fun hs ht h _ hA => augment_eq hA ((R.adapted hs ht h).mono (ℱ.le _) le_rfl)
    (R.mean hs ht h)
  law := fun hs ht h _ hA => augment_eq hA
    ((R.adapted hs ht h).mono (ℱ.le _) le_rfl).neg.exp (R.law hs ht h)

instance completion_probability (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩

end StableHeat.Poisson
