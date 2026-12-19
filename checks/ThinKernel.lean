import checks.LargeRemainder
import StableHeat.High.Source

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)

def bandInd (ξ z : ℝ) : ℝ := if 0 < z ∧ z ≤ ξ then 1 else 0

lemma band_nonneg (ξ z) : 0 ≤ bandInd ξ z := by unfold bandInd; split <;> norm_num
lemma band_meas {S : Type*} [MeasurableSpace S] {f g : S → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun i => bandInd (f i) (g i)) :=
  Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hg).inter
    (measurableSet_le hg hf)) measurable_const measurable_const

def totalAt (u v : SPDE.Density Ω) (p : Site Ω) (y : ℝ) :=
  localDensity u p y + localDensity v p y

def thinKernel (u v : SPDE.Density Ω) (h ξ B : ℝ) (p : Site Ω) (y : ℝ) :=
  if B ≤ Aₛ u v h p then heatTest h p.1 y*bandInd ξ (totalAt u v p y) else 0

def thickKernel (u v : SPDE.Density Ω) (h ξ : ℝ) (p : Site Ω) (y : ℝ) :=
  heatTest (2*h) p.1 y * (bandInd ξ (totalAt u v p y) * Aₛ u v (3*h) (y,p.2))

def thin (u v : SPDE.Density Ω) (h ξ B : ℝ) (p : Site Ω) :=
  ∫ y, thinKernel u v h ξ B p y

def thick (u v : SPDE.Density Ω) (h ξ : ℝ) (p : Site Ω) :=
  ∫ y, thickKernel u v h ξ p y

omit m in
lemma thin_formula (u v : SPDE.Density Ω) (h ξ B : ℝ) (p : Site Ω) :
    thin u v h ξ B p = if B ≤ Aₛ u v h p then
      ∫ y, heatTest h p.1 y * bandInd ξ (totalAt u v p y) else 0 := by
  by_cases h' : B ≤ Aₛ u v h p <;> simp [thin,thinKernel,h']

omit m in
lemma thin_bounds (u v : SPDE.Density Ω) (hh : 0 < h) (ξ B : ℝ) (p : Site Ω) (y) :
    0 ≤ thinKernel u v h ξ B p y ∧
      thinKernel u v h ξ B p y ≤ heatTest h p.1 y * bandInd ξ (totalAt u v p y) := by
  have hn := mul_nonneg (heat_pos hh p.1 y).le (band_nonneg ξ (totalAt u v p y))
  unfold thinKernel
  split
  · exact ⟨hn,le_rfl⟩
  exact ⟨le_rfl,hn⟩

omit [IsProbabilityMeasure P] in
lemma thick_nn (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hh : 0 < h)
    (ξ : ℝ) (p : Site Ω) (y) : 0 ≤ thickKernel u v h ξ p y :=
  mul_nonneg (heat_pos (by positivity : 0 < 2*h) _ _).le
    (mul_nonneg (band_nonneg _ _) (Aₛ_nn (by positivity) hx.nonneg hy.nonneg _))

end Details

end Manuscript

#print axioms Manuscript.Details.band_meas
#print axioms Manuscript.Details.thin_formula
#print axioms Manuscript.Details.thin_bounds
#print axioms Manuscript.Details.thick_nn

