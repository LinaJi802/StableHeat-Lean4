import checks.HeatOnStrip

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

/-- Spatial smoothing reconstructed from the path via deterministic
    times. No measurability on the path space beyond cylinder events. -/
def heatedPanel (n : ℕ) (b : SPDE.Sample) (z : ℝ × ℝ) : ℝ :=
  liminf (fun j => M (mesh n) z.2 (b (Joint.Round.nextTime j z.1).toNNReal)) atTop

def heatedPath (T : ℝ) (n : ℕ) (b : SPDE.Sample) : Lone T := pack T (heatedPanel n b)

lemma heatedPanel_meas (n : ℕ) : Measurable (uncurry (heatedPanel n)) := by
  refine Measurable.liminf fun j => ?_
  have hm : Measurable (fun p : SPDE.Sample × ℝ × ℝ =>
      p.1 (Joint.Round.nextTime j p.2.1).toNNReal) := by
    refine Joint.Round.sample (Y := fun i (p : SPDE.Sample × ℝ × ℝ) => p.1 (Joint.Round.q i).toNNReal)
      ((Joint.Round.midx j).comp measurable_snd.fst) (fun i => ?_)
    exact (measurable_pi_apply _).comp measurable_fst
  exact Physical.mM hm measurable_const measurable_snd.snd

lemma heatedPath_meas (T : ℝ) (n : ℕ) : Measurable (heatedPath T n) :=
  pack_meas T (heatedPanel_meas n)

lemma heatedPanel_eq {b : SPDE.Sample} (hc : IsCadlag b) (n : ℕ) (z : ℝ × ℝ) :
    heatedPanel n b z = M (mesh n) z.2 (b z.1.toNNReal) := by
  have he : Tendsto
      (fun j => M (mesh n) z.2 (b (Joint.Round.nextTime j z.1).toNNReal)) atTop
      (𝓝 (M (mesh n) z.2 (b z.1.toNNReal))) :=
    ((Joint.M_cont (mesh_pos n) _).tendsto _).comp
      (((cadlag_up hc).isRightContinuous _).tendsto.comp (Joint.Round.limit _))
  exact he.liminf_eq

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.heatedPanel_meas
#print axioms Manuscript.Mesh.heatedPath_meas
#print axioms Manuscript.Mesh.heatedPanel_eq

