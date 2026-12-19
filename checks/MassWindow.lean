import checks.ShrinkingWindows
import StableHeat.Success.Joint
import StableHeat.Loeb.Read

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

def cell (x r : ℝ) := Icc (x-r/8) (x+r/8)

def centerMass (x r : ℝ) (u : States) :=
  ((u.1 : Measure ℝ) - (u.2 : Measure ℝ)).real (cell x r)

def insideBall (x r : ℝ) (u : States) := 3 * net u / 4 ≤ centerMass x r u

lemma inside_prob {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hr : 0 < r)
    (hf : (∫⁻ y, sqMark x y ∂ρ) < ∞)
    (hv : (∫⁻ y, sqMark x y ∂ρ).toReal ≤ r^2/256) :
    (3:ℝ)/4 ≤ ρ.real (cell x r) := by
  let f := fun y => (y-x)^2
  let g := (cell x r).indicator (1 : ℝ → ℝ)
  have hn : 0 ≤ᵐ[ρ] f := ae_of_all _ fun _ => sq_nonneg _
  have hm : Measurable f := by unfold f;fun_prop
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp hf.ne
  have hg : Integrable g ρ := (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have he : (∫ y, f y ∂ρ) ≤ r^2/256 := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
    exact hv
  have hu : (∫ y, r^2/64 - r^2/64 * g y ∂ρ) ≤ ∫ y, f y ∂ρ := by
    refine integral_mono ((integrable_const _).sub (hg.const_mul _)) hi ?_
    intro y
    by_cases hy : y ∈ cell x r
    · simp only [g,indicator_of_mem hy,Pi.one_apply,mul_one,sub_self]
      exact sq_nonneg _
    dsimp only
    rw [show g y = 0 from indicator_of_notMem hy _,mul_zero,sub_zero]
    change _ ≤ (y-x)^2
    simp only [cell,mem_Icc,not_and_or,not_le] at hy
    rcases hy with h|h
    · nlinarith only [sq_nonneg (x-r/8-y),mul_nonneg (sub_nonneg.mpr h.le) hr.le]
    · nlinarith only [sq_nonneg (y-(x+r/8)),mul_nonneg (sub_nonneg.mpr h.le) hr.le]
  have h : (∫ y, g y ∂ρ) = ρ.real (cell x r) := integral_indicator_one measurableSet_Icc
  rw [integral_sub (integrable_const _) (hg.const_mul _),integral_const_mul,h,
    integral_const,probReal_univ,one_smul] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hu,he]

lemma from_moment (hr : 0 < r) (ho : Ordered u) (hp : 0 < net u)
    (hf : (∫⁻ y, sqMark x y ∂excessLaw u.1 u.2) < ∞)
    (hv : (∫⁻ y, sqMark x y ∂excessLaw u.1 u.2).toReal ≤ r^2/256) :
    insideBall x r u := by
  unfold net at hp
  let _ := excessLaw_prob ho hp
  have h := inside_prob hr hf hv
  rw [Measure.real_def,excessLaw,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le,inv_mul_eq_div,le_div_iff₀ hp] at h
  unfold insideBall centerMass net
  rw [Measure.real_def]
  linarith only [h]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.inside_prob
#print axioms StableHeat.Cut.Concentration.from_moment

