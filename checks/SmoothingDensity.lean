import checks.MeasurePathSmoothing

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

open Physical Bands
open scoped StableHeat.Joint
variable {T s : ℝ} {n : ℕ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {v : ℕ → ℝ × ℝ → ℝ}

open HalfLine
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {𝓖 : Filtration ℝ≥0 m} {𝓖' : Filtration ℝ≥0 m'}
  {a : ℝ} {μ : SPDE.State} {X : HalfLine.Process Ω} {u' : SpaceDensity Ω}
  {N : HalfLine.Rain a P 𝓖} {N' : HalfLine.Rain a P' 𝓖'}
  {Y : HalfLine.Process Ω'} {v' : SpaceDensity Ω'}

theorem heatedPath_limit (h : DensityPath P 𝓖 μ X u') (T : ℝ) :
    ∀ᵐ w ∂P, Tendsto (fun n => heatedPath T n (fun t => X t w)) atTop
      (𝓝 (Statement.densityL1 u' T w)) := by
  filter_upwards [Statement.representsL1 h T,h.cadlag,
    Measure.ae_ae_of_ae_prod h.represents] with w hw hc he
  apply smooth_strip_limit (v := fun n => heatedPanel n (fun t => X t w)) hw.1
  · intro n
    exact (heatedPanel_meas n).comp (f := fun z : ℝ × ℝ => ((fun t => X t w),z))
      (measurable_const.prodMk measurable_id')
  have hst : spanTime T ≤ volume.restrict (Ioi (0:ℝ)) :=
    Measure.restrict_mono_set _ Ioc_subset_Ioi_self
  have ht := he.filter_mono (ae_mono hst)
  filter_upwards [ht] with t hh
  have hm := h.extend.predictable.space t w
  have hn := h.nonneg t.toNNReal w
  refine ⟨⟨hm,hn,density_int (μ := X t.toNNReal w) hm hn hh⟩,fun n x => ?_⟩
  rw [heatedPanel_eq hc]
  exact (M_density (μ := X t.toNNReal w) hm hn hh (mesh_pos n) x).trans
    (av_eq hm (mesh_pos n) x).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.heatedPath_limit

