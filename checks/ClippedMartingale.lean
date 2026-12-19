import checks.FixedJumpBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}
variable {F : Poisson.Field Ω} {H : SPDE.Density Ω} {I : ℝ → Ω → ℝ}

lemma process_centered (hc : FiniteCost P a ℱ (segmentField F 0 T))
    (hI : IntegralOn N F T I) (hs : s ∈ Icc 0 T) :
    Poisson.IsIntegral N False 0 s (segmentField (segmentField F 0 T) 0 s) (I s) ∧
    Integrable (I s) P ∧ (∫ w, I s w ∂P) = 0 := by
  have hi := (hc.integral_iff le_rfl hs.1 (X := I s)).mp (by
    rw [segment_iterate _ le_rfl hs.2]; exact hI.fixed s hs)
  exact ⟨hi,hi.centered.1,by simpa using hi.centered.2 univ MeasurableSet.univ⟩

theorem process_martingale (hc : FiniteCost P a ℱ (segmentField F 0 T))
    (hI : IntegralOn N F T I) (hT : 0 ≤ T) :
    Martingale (fun r : ℝ≥0 => I (min (r : ℝ) T)) (HalfLine.shorten ℱ) P := by
  have hb (r : ℝ≥0) : min (r:ℝ) T ∈ Icc 0 T :=
    ⟨le_min r.coe_nonneg hT, min_le_right _ _⟩
  constructor
  · intro i
    exact ((hI.adapted _ (hb i)).mono (ℱ.mono (min_le_left _ _)) le_rfl).stronglyMeasurable
  intro i j hij
  change P[I (min (j:ℝ) T) | ℱ (i:ℝ)] =ᵐ[P] I (min (i:ℝ) T)
  have hi := process_centered hc hI (hb i)
  have hj := process_centered hc hI (hb j)
  have hd : (i:ℝ) ≤ (j:ℝ) := hij
  rcases le_total (i:ℝ) T with h|h
  · have hv := hc.conditional hi.1 hj.1 (hb i).1 (min_le_min hd le_rfl)
    simpa only [min_eq_left h] using hv.symm
  · have ht := h.trans hd
    rw [min_eq_right h,min_eq_right ht]
    have hf := hI.adapted T ⟨hT,le_rfl⟩
    have hg := (process_centered hc hI (show T ∈ Icc (0:ℝ) T from ⟨hT,le_rfl⟩)).2.1
    exact EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le _) ((hf.mono (ℱ.mono h) le_rfl).stronglyMeasurable) hg)

end Details

end Manuscript

#print axioms Manuscript.Details.process_centered
#print axioms Manuscript.Details.process_martingale

