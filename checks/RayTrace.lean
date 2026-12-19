import checks.RemovingExit
import checks.TransitTrace
import checks.GapRight
import checks.BeforeMark

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}

def rayPrior (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (r : ℝ) (w : Ω) :=
  mixed (rayV a T x r) (rayW E T x r) (Paper.prior X w r)

lemma ray_limit {ι : Type*} {l : Filter ι} {U : ι → State} {r : ι → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hs : s < T)
    (hu : Tendsto U l (𝓝 μ)) (hr : Tendsto r l (𝓝 s)) :
    Tendsto (fun i => mixed (rayV a T x (r i)) (rayW E T x (r i)) (U i)) l
      (𝓝 (mixed (rayV a T x s) (rayW E T x s) μ)) := by
  have hp := sub_pos.mpr hs
  have hv := hr.const_sub T
  obtain ⟨S,_⟩ := (Shooting.canonical a ha).stationary (Shooting.canonical_even ha)
  obtain ⟨R,_⟩ := E.H_stationary (p_bounds ha).1 (p_bounds ha).2
  unfold mixed transform rayV rayW Geometric.kernel Geometric.shape
  simp_rw [F_eq ha,G_eq E,eval_scale]
  exact (((hv.rpow_const (.inl hp.ne')).mul
    (Growth.Laplace.dilation_lim S hu hv hp x)).neg.rexp).mul
    ((hv.rpow_const (.inl hp.ne')).mul
      ((Growth.Laplace.dilation_lim R hu hv hp x).const_mul _))

omit m in
lemma ray_left {w : Ω} (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hw : IsCadlag (fun r => X (max r 0) w)) (hs : s ∈ Ioo (0:ℝ) T) :
    Tendsto (fun r => rayM E T x X r w) (𝓝[<] s) (𝓝 (rayPrior E T x X s w)) :=
  ray_limit ha E x hs.2 (Growth.Sampling.prior_limit hw hs.1) nhdsWithin_le_nhds

omit m in
lemma ray_right {w : Ω} (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hw : IsCadlag (fun r => X (max r 0) w)) (hs : s ∈ Ico (0:ℝ) T) :
    Tendsto (fun r => rayM E T x X r w) (𝓝[Icc s T] s) (𝓝 (rayM E T x X s w)) :=
  ray_limit ha E x hs.2 (right_state hw ⟨hs.1,hs.2.le⟩) nhdsWithin_le_nhds

end Details

end Manuscript

#print axioms Manuscript.Details.ray_limit
#print axioms Manuscript.Details.ray_left
#print axioms Manuscript.Details.ray_right

