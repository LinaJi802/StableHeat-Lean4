import checks.EveryGapJump
import checks.Inverse

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



namespace Couple
variable (H : Couple a d μ ν m)
include H

lemma reverse_integral (ht : t ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[flow a t] A) :
    (∫ ω in A, m / excess a d μ ν t ω ∂biased a d μ ν m) = (base a).real A := by
  let _ := H.prob
  have he : A ∩ lives (excess a d μ ν) t =ᵐ[base a] A := by
    filter_upwards [H.path_positive] with ω h
    simp only [Set.mem_inter_iff,show ω ∈ lives (excess a d μ ν) t from h t ht.1,and_true]
  rw [H.backed.divide_event (U := fun _ => m) ht measurable_const hA,setIntegral_congr_set he,
    setIntegral_const,smul_eq_mul,mul_div_cancel_right₀ _ H.pos.ne']

theorem reverse_law (ht : t ∈ Icc (0:ℝ) 1) :
    (base a).trim ((flow a).le t) = ((biased a d μ ν m).withDensity
      fun ω => ENNReal.ofReal (m / excess a d μ ν t ω)).trim ((flow a).le t) := by
  let _ := H.prob
  have hi := H.backed.divide_int (U := fun _ => m) ht measurable_const (integrable_const m)
  have hn : ∀ᵐ ω ∂biased a d μ ν m, 0 ≤ m / excess a d μ ν t ω :=
    (H.backed.positive ht).mono fun _ h => div_nonneg H.pos.le (le_of_lt h)
  refine @Measure.ext _ (flow a t) _ _ fun E hE => ?_
  rw [trim_measurableSet_eq ((flow a).le _) hE,trim_measurableSet_eq ((flow a).le _) hE,
      withDensity_apply _ ((flow a).le _ _ hE),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hn),
      H.reverse_integral ht hE,ofReal_measureReal]

end Couple

end StableHeat.Cut

#print axioms StableHeat.Cut.Couple.reverse_integral
#print axioms StableHeat.Cut.Couple.reverse_law

