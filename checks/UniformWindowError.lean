import checks.WindowTailCost
import checks.StrictPairGap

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

theorem uniform_window_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) {n : ℕ}
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hj : IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T J)
    (ht : t ∈ Icc 0 T) (hT : T ≤ 3) :
    Budget P (fun w => (I t w - J t w)^2) (Cut.err a d * tail (box n) (heatBox t μ)) := by
  have hh : IntegralOn R.toNoise (remainderField R d μ n) t (I-J) :=
    integral_subtract (initial_interval hi (ht.2.trans hT)) (initial_interval hj ht.2)
      (fun _ _ => rfl)
  have he := integral_on_isometry hh ht.1 (remainder_known R d μ n)
    (remainder_square R ha hd μ ht.1 n)
  exact ⟨ae_of_all _ fun _ => sq_nonneg _,he.1.integrable_sq,
    he.2.trans_le (window_cost R ha hd μ ht.1 n).le⟩

def CoversBoth (n : ℕ) (T : ℝ) (μ : SPDE.State) : Prop :=
  tail (box n) (heatBox (earlyTime T) μ) + tail (box n) (heatBox T μ) ≤ T * mass μ / 100000000

theorem eventually_covers_both (H : ShortWindow a μ T) :
    ∀ᶠ n in atTop, CoversBoth n T μ := by
  have hh := (tail_zero (heatBox_budget (early_mem H).1.le μ).int).add
    (tail_zero (heatBox_budget H.time.1.le μ).int)
  rw [add_zero] at hh
  have hp : 0 < T * mass μ / 100000000 :=
    div_pos (mul_pos H.time.1 (Mix.mass_pos H.initial)) (by norm_num)
  filter_upwards [hh.eventually (gt_mem_nhds hp)] with n hn
  exact le_of_lt hn

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.uniform_window_error
#print axioms Manuscript.Mesh.CoversBoth
#print axioms Manuscript.Mesh.eventually_covers_both

