import checks.SamplingIdentities
import StableHeat.Atoms.Identify

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! No equation beyond T is assumed. A terminal stopped innovation
generates the corresponding martingale even if T is the last time of
the segment. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

theorem local_conditional (H : Segment N μ X u T)
    (hτ : Localization P ℱ X τ) (ht : TestedUntil N X u τ T) (n : ℕ)
    (hf : SPDE.Test f) (hs : 0 ≤ s) (he : s ≤ T) :
    innovation X f (τ n) 0 s =ᵐ[P] P[innovation X f (τ n) 0 T | ℱ s] := by
  have h0 := ht n f hf 0 le_rfl T (hs.trans he) le_rfl
  have h1 := ht n f hf 0 le_rfl s hs he
  have h2 := ht n f hf s hs T he le_rfl
  have hj : innovation X f (τ n) 0 T =ᵐ[P] fun w =>
      innovation X f (τ n) 0 s w + innovation X f (τ n) s T w := by
    filter_upwards [H.cadlag] with w hw
    exact (output_join f hf hw (le_min le_rfl (hτ.bounds n w).1)
      (min_le_min hs le_rfl) (min_le_min he le_rfl)).symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) h0.centered.1
    (fun _ _ _ => h1.centered.1.integrableOn) _ (h1.adapted hs).1.aestronglyMeasurable
  intro A hA _
  rw [integral_congr_ae (ae_restrict_of_ae hj),integral_add h1.centered.1.integrableOn
    h2.centered.1.integrableOn,h2.centered.2 _ hA,add_zero]

theorem capped_conditional (H : Segment N μ X u T)
    (hτ : Localization P ℱ X τ) (ht : TestedUntil N X u τ T) (n : ℕ)
    (hf : SPDE.Test f) (hs : 0 ≤ s) (he : 0 ≤ T) :
    innovation X f (τ n) 0 (min s T) =ᵐ[P] P[innovation X f (τ n) 0 T | ℱ s] := by
  rcases le_total s T with h|h
  · rw [min_eq_left h]; exact local_conditional H hτ ht n hf hs h
  have hi := ht n f hf 0 le_rfl T he le_rfl
  have hm := (hi.adapted he).1.mono (ℱ.mono h) le_rfl
  rw [min_eq_right h,condExp_of_stronglyMeasurable (ℱ.le s) hm.stronglyMeasurable hi.centered.1]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.local_conditional
#print axioms StableHeat.Growth.Sampling.capped_conditional

