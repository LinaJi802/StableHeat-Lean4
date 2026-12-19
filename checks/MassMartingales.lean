import checks.ReverseLaw

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



abbrev unitFlow (a : ℝ) : Filtration (Icc (0:ℝ) 1) (inferInstance : MeasurableSpace World) :=
  ⟨fun i => flow a i.val,fun _ _ h => (flow a).mono h,fun i => (flow a).le i.val⟩

namespace Couple
variable (H : Couple a d μ ν m)
include H

theorem forward_martingale :
    Martingale (fun i : Icc (0:ℝ) 1 => excess a d μ ν i.val) (unitFlow a) (base a) := by
  refine ⟨fun i => (excess_meas a d μ ν i.val).stronglyMeasurable,?_⟩
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le _)
    (H.int j.property.1) (fun _ _ _ => (H.int i.property.1).integrableOn)
    (fun _ hA _ => (H.fair i.property.1 hij hA).symm)
    (excess_meas a d μ ν i.val).aestronglyMeasurable).symm

theorem reverse_martingale :
    Martingale (fun (i : Icc (0:ℝ) 1) ω => m / excess a d μ ν i.val ω)
      (unitFlow a) (biased a d μ ν m) := by
  let _ := H.prob
  have hm (i : Icc (0:ℝ) 1) : Measurable[flow a i.val]
      (fun ω => m / excess a d μ ν i.val ω) :=
    measurable_const.div (excess_meas ..)
  have hi (i : Icc (0:ℝ) 1) :=
    H.backed.divide_int (U := fun _ => m) i.property measurable_const (integrable_const m)
  refine ⟨fun i => (hm i).stronglyMeasurable,?_⟩
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le _)
    (hi j) (fun _ _ _ => (hi i).integrableOn)
    (fun _ hA _ => (H.reverse_integral i.property hA).trans
      (H.reverse_integral j.property ((flow a).mono hij _ hA)).symm)
    (hm i).aestronglyMeasurable).symm

end Couple

end StableHeat.Cut

#print axioms StableHeat.Cut.Couple.forward_martingale
#print axioms StableHeat.Cut.Couple.reverse_martingale

