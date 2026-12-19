import checks.WindowPeakPair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

open HalfLine (supNorm supNorm_bound)

lemma sigma_window_eq (H : ShortWindow a μ T) (hd : 0 < d) (n : ℕ) :
    sigma a d T μ ^ 2 =
      errorConstant a * (supNorm (winTest n))^2 * T * mass μ * d^(2-a) := by
  rw [sigma_sq H hd,exact_error_constant,win_norm]
  ring

theorem window_excess (R : Rain a P ℱ) (H : ShortWindow a μ T) (hd : 0 < d)
    (hsmall : 240 * d ≤ sigma a d T μ) {n : ℕ} (hn : CoversBoth n T μ)
    (hi : IntegralOn R.toNoise (cutoff a d (winTest n) (R.field d μ)) T I)
    (hj : IntegralOn R.toNoise (tested a (winTest n) (R.field d μ)) T J) :
    (1001/1000) * (errorConstant a * (supNorm (winTest n))^2 * T * mass μ * d^(2-a)) <
      ∫ w, peak (I-J) T w ^ 2 ∂P := by
  have he : IntegralOn R.toNoise
      (missing a d (winTest n) (R.field d μ)) T (J-I) :=
    integral_subtract hj hi (fun _ _ => rfl)
  have hc := sample_cutoff_bound R H.range hd μ H.time.1.le
    (win_valid n).meas (supNorm_bound (win_valid n)) hi hj
  rw [← sigma_window_eq H hd n]
  simp_rw [peak_sub_comm I J]
  apply window_lower R H hd hsmall hn he
  simp_rw [peak_sub_comm J I]
  exact hc.int

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.sigma_window_eq
#print axioms Manuscript.Mesh.window_excess

