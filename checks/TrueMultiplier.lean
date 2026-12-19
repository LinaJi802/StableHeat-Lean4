import checks.SynchronizedMarks

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper
variable {ξ : Mark} {H : Twin N μ η X Y u u'}

namespace Synchronized
variable (U : Synchronized a X Y u u' w₀ ξ)
include U
omit m [IsProbabilityMeasure P]

lemma nonnegative_gap (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : ξ.1 ≤ t) (x : ℝ) :
    0 ≤ beforeGap X Y a h t x ξ.1 w₀ := by
  rw [beforeGap,U.difference_eq]
  exact U.samples.nn (infinite_data ha (show 0 < t+h-ξ.1 by linarith) x)

theorem multiplier (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : ξ.1 ≤ t) (x z : ℝ) :
    Laplace.G X Y a z h t x ξ.1 w₀ =
      beforeG X Y a z h t x ξ.1 w₀ * changeAt X Y u u' a 1 h t x w₀ ξ := by
  rcases (U.nonnegative_gap ha hh hs x).eq_or_lt with he|hp
  · have hr : 0 < t+h-ξ.1 := by linarith
    have hv : Data (cone a (t+h) x ξ.1) := infinite_data ha hr x
    have hpos : ∀ y, 0 < cone a (t+h) x ξ.1 y := fun _ =>
      mul_pos (rpow_pos_of_pos hr _) ((spectral.1 a ha).positive _)
    have h0 := U.no_offset hv hpos he.symm
    unfold beforeGap at he
    rw [Laplace.G,beforeG,Laplace.score_eq,Laplace.score_eq,U.gap hv.toBB,h0,← he]
    simp
  exact U.multiplier_at ha hh hs hp z

end Synchronized

theorem all_multipliers (H : Twin N μ η X Y u u') (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ 1 → N.N w {p} ≠ 0 →
      ∀ h t : ℝ, 0 < h → p.1 ≤ t → ∀ x z : ℝ,
        Laplace.G X Y a z h t x p.1 w =
          beforeG X Y a z h t x p.1 w * changeAt X Y u u' a 1 h t x w p := by
  filter_upwards [synchronous H ha] with w hw p ht hp h t hh hs x z
  exact (hw p ht hp).multiplier ha hh hs x z

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Synchronized.multiplier
#print axioms StableHeat.Growth.Sampling.all_multipliers

