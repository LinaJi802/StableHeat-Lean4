import checks.HalfTimePointBound
import checks.GaussianDominance
import checks.GaussianLower
import StableHeat.Linear.Transport

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}

/-- Positive-time comparison allows independent inequalities in the two equations. -/
theorem barrier_le (ha : a ∈ Ioo (1:ℝ) 2) (h : Trajectory U F₀) (k' : Trajectory V G₀)
    (hn : ∀ r > 0, ∀ y, 0 ≤ U r y) (hm : ∀ r > 0, ∀ y, 0 ≤ V r y)
    (hu : ∀ r > 0, ∀ y, F₀ r y + U r y ^ a ≤ 0)
    (hv : ∀ r > 0, ∀ y, 0 ≤ G₀ r y + V r y ^ a)
    (hs : 0 < s) (hst : s ≤ t) (h₀ : ∀ y, U s y ≤ V s y) (x) : U t x ≤ V t x := by
  obtain ⟨C,hC,hb⟩ := k'.bound s t hs hst
  have ha' := zero_lt_one.trans ha.1
  let c := a*C^(a-1)
  have hc : 0 ≤ c := mul_nonneg ha'.le (rpow_nonneg hC _)
  apply sub_nonpos.mp
  apply (h.sub k').nonpositive hs hst hc (fun y => sub_nonpos.mpr (h₀ y)) _ x
  intro r hr y b hb' hy
  have hr' := hs.trans_le hr.1
  have h₁ := hn _ hr' y
  have h₂ := hm _ hr' y
  have hp := hu _ hr' y
  have hq := hv _ hr' y
  rcases le_total (V r y) (U r y) with hle|hle
  · linarith only [hp,hq,rpow_le_rpow h₂ hle ha'.le,mul_nonneg hc (sub_nonneg.mpr hy)]
  have hh : a * (V r y)^(a-1) ≤ c := mul_le_mul_of_nonneg_left (rpow_le_rpow h₂
    ((le_abs_self _).trans (hb _ hr y)) (sub_nonneg.mpr ha.1.le)) ha'.le
  linarith only [hp,hq,pow_mono_residual ha.1 h₁ hle hh,mul_nonneg hc hb']

theorem zoom_trajectory {b z : ℝ → ℝ} (S : Shape f) (hb : Amplitude b z) :
    Trajectory (zoom b f) (parabolic (zoom b f)) := by
  apply (S.similarity hb).replace
  intro s hs x
  rw [zoom_residual hs (hb.diff s hs) S.df S.dd]
  ring

lemma upper_trajectory (hd : 0 < d) (a C : ℝ) :
    Trajectory (upperTrial a d C) (parabolic (upperTrial a d C)) :=
  zoom_trajectory (Linear.shape_E hd).some (power_amplitude C _)

end Details

end Manuscript

#print axioms Manuscript.Details.barrier_le
#print axioms Manuscript.Details.zoom_trajectory
#print axioms Manuscript.Details.upper_trajectory

