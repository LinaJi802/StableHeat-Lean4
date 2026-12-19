import checks.CoupledAreaLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

variable [IsProbabilityMeasure P]
  {N : Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}

/-- Reading the difference under the integral uses integrability of both
mass paths. The displayed integral is on the original closed interval. -/
lemma difference_area (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (hm : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hn : Measurable (fun z : Ω × ℝ => Y z.2 z.1)) :
    ∀ᵐ w ∂P, Area.area X w - Area.area Y w =
      ∫ s in Icc (1:ℝ) 3, (SPDE.eval (X s w) (fun _ => 1) - SPDE.eval (Y s w) (fun _ => 1)) := by
  have h := Area.total_sub (Area.fair hx ha hm) (Area.fair hy ha hn)
  filter_upwards [h] with w hw
  rw [integral_Icc_eq_integral_Ioc]
  simp only [eval_one]
  exact hw.symm

lemma signed_probability (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (hm : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (hn : Measurable (fun z : Ω × ℝ => Y z.2 z.1)) (ξ : ℝ) :
    P.real {w | ξ ≤ |Area.area X w - Area.area Y w|} =
      P.real {w | ξ ≤ |∫ s in Icc (1:ℝ) 3, (SPDE.eval (X s w) (fun _ => 1) -
        SPDE.eval (Y s w) (fun _ => 1))|} := by
  apply congrArg ENNReal.toReal
  refine measure_congr ?_
  filter_upwards [difference_area ha hx hy hm hn] with w hw
  simp only [hw]

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.difference_area
#print axioms Manuscript.Mesh.Coupled.signed_probability

