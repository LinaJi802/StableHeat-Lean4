import checks.ZoomIntensity

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Counting
variable {f : Mark → ℝ} {ν : Measure Mark}

lemma small_iff (u s t) : D.elapsed u ∈ Ioc s t ↔ u ∈ Ioc (D.clock s) (D.clock t) := by
  rw [mem_Ioc,mem_Ioc,←D.mono.lt_iff_lt,← D.mono.le_iff_le,D.clock_elapsed]

lemma big_iff (u s t) : D.clock u ∈ Ioc s t ↔ u ∈ Ioc (D.elapsed s) (D.elapsed t) := by
  rw [mem_Ioc,mem_Ioc,←D.mono_inv.lt_iff_lt,← D.mono_inv.le_iff_le,D.elapsed_clock]

lemma earlier (hs : 0 ≤ s) (hf : Slab a s t f) (p : Mark) (hp : p ∉ after D.S) :
    f (D.small p) = 0 := by
  refine hf.time _ fun h => hp ?_
  have he := (D.small_iff p.1 s t).mp h
  exact (show D.S ≤ D.clock s by simpa using D.mono.monotone hs).trans_lt he.1

lemma small_slab (hs : 0 ≤ s) (hf : Slab a s t f) :
    Slab a (D.clock s) (D.clock t) (f ∘ D.small) := by
  obtain ⟨C,hC⟩ := hf.size
  refine ⟨hf.meas.comp D.msmall,⟨C,fun p => hC _⟩,fun p hp =>
    hf.time _ (fun h => hp ((D.small_iff p.1 s t).mp h)),?_⟩
  have hm : MeasurableSet (support f) := hf.meas (measurableSet_singleton 0).compl
  have hu : D.small ⁻¹' support f ⊆ after D.S :=
    fun p hp => by_contra fun h => hp (D.earlier hs hf p h)
  have he := D.map_small
  have hv := congrArg (fun ν : Measure Mark => ν (support f)) he
  rw [Measure.map_apply D.msmall hm,later,Measure.restrict_apply (D.msmall hm),
    inter_eq_left.mpr hu] at hv
  exact hv.trans_lt hf.finite

lemma big_slab (hf : Slab a s t f) : Slab a (D.elapsed s) (D.elapsed t) (f ∘ D.big) := by
  obtain ⟨C,hC⟩ := hf.size
  refine ⟨hf.meas.comp D.mbig,⟨C,fun p => hC _⟩,fun p hp =>
    hf.time _ (fun h => hp ((D.big_iff p.1 s t).mp h)),?_⟩
  have hm : MeasurableSet (support f) := hf.meas (measurableSet_singleton 0).compl
  have hv := congrArg (fun ν : Measure Mark => ν (support f)) D.map_big
  rw [Measure.map_apply D.mbig hm] at hv
  exact hv.trans_lt ((Measure.le_iff'.mp Measure.restrict_le_self _).trans_lt hf.finite)

def reduce (ν : Measure Mark) := (later D.S ν).map D.small

lemma read_reduce (ν : Measure Mark) (hm : Measurable f)
    (he : ∀ p ∉ after D.S, f (D.small p) = 0) :
    (∫ p, f p ∂D.reduce ν) = ∫ p, f (D.small p) ∂ν := by
  rw [reduce,integral_map D.msmall.aemeasurable hm.aestronglyMeasurable]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero he

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.small_slab
#print axioms StableHeat.Restart.Zoom.big_slab
#print axioms StableHeat.Restart.Zoom.read_reduce

