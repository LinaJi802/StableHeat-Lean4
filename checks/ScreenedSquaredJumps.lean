import checks.AllThreeScreens
import checks.BackgroundSquare


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open Manuscript.Sobolev
variable {φ : ℝ → ℝ}


variable {I : Measure (ℝ × ℝ)} {J₀ : ℝ × ℝ → ℝ}

def SpatialL2 (I : Measure (ℝ × ℝ)) (r x : ℝ) (J₀ : ℝ × ℝ → ℝ) : Prop :=
  Integrable (fun q => J₀ q ^ 2) I ∧
  Tendsto (fun n => ∫ q, (screen n (coord r x q.1)*J₀ q - J₀ q)^2 ∂I)
    atTop (𝓝 0)

theorem spatial_l2 (hi : Integrable (fun q => J₀ q ^ 2) I) (r x : ℝ) :
    SpatialL2 I r x J₀ := by
  let g (n : ℕ) (q : ℝ × ℝ) := screen n (coord r x q.1)
  have hg (n) : Measurable (g n) :=
    (screen_test n).1.continuous.measurable.comp
      (show Measurable (fun q : ℝ × ℝ => coord r x q.1) by unfold coord; fun_prop)
  have he (n) (q) : (g n q * J₀ q - J₀ q)^2 = (g n q-1)^2 * J₀ q ^ 2 := by ring
  refine ⟨hi,?_⟩
  have h₀ : (0:ℝ) = ∫ _ : ℝ × ℝ, (0:ℝ) ∂I := by simp
  rw [h₀]
  refine tendsto_integral_of_dominated_convergence (fun q => J₀ q ^ 2) ?_ hi ?_ ?_
  · intro n
    simp_rw [show ∀ q, (screen n (coord r x q.1) * J₀ q - J₀ q)^2 =
      (g n q-1)^2 * J₀ q ^ 2 from he n]
    exact (((hg n).sub measurable_const).pow_const _).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · intro n
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),he n]
    have hu : g n q ∈ Icc (0:ℝ) 1 := ⟨cutoff_nn _ _,cutoff_le _ _⟩
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hu.1,hu.2])
  filter_upwards with q
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [screen_flat (coord r x q.1)] with n hn
  simp [hn.1]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.spatial_l2

