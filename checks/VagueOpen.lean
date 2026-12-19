import checks.VagueBounds

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U V K : Set X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
  {E : Type*} [MeasurableSpace E] {Y : E → Measure X}

def TestFamily (U : Set X) := {f : X → ℝ // Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}

def observe (f : TestFamily U) (μ : Measure X) := ∫ x, f.val x ∂μ

lemma vague_open (hfin : ∀ z, FiniteInside U (Y z))
    (hm : ∀ f : TestFamily U, Measurable fun z => observe f (Y z))
    (hV : IsOpen V) (hv : V ⊆ U) : Measurable fun z => Y z V := by
  obtain ⟨K,_,hK,_,hc,_,_,hs,_,he⟩ := open_exhaustion hV
  choose f hf hs' ht he' hb using fun n => support_test (hc n) hV (hs n)
  let R : ℕ → TestFamily U := fun n => ⟨f n,hf n,hs' n,(ht n).trans hv⟩
  refine measurable_of_tendsto_metrizable (fun n => (hm (R n)).ennreal_ofReal)
    (tendsto_pi_nhds.mpr fun z => ?_)
  have hi := tendsto_measure_iUnion_atTop (μ := Y z) hK
  rw [he] at hi
  have hl (n) := vague_bounds (hfin z) (hc n) hV hv (hf n) (hs' n) (ht n) (he' n) (hb n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hi tendsto_const_nhds
    (fun n => (hl n).1) (fun n => (hl n).2)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma open_measurable (ho : ∀ V, IsOpen V → Measurable fun z => Y z V)
    (hfinite : ∀ z, IsFiniteMeasure (Y z)) : Measurable Y := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  induction A,hA using MeasurableSpace.induction_on_inter
    (show (inferInstance : MeasurableSpace X) = borel X from BorelSpace.measurable_eq) isPiSystem_isOpen with
  | empty => simp
  | basic B h => exact ho _ h
  | compl B h ih =>
    have he : (fun z => Y z Bᶜ) = fun z => Y z univ - Y z B :=
      funext fun z => measure_compl h (measure_ne_top (Y z) _)
    rw [he]
    exact (ho _ isOpen_univ).sub ih
  | iUnion B hd hm ih =>
    have he : (fun z => Y z (⋃ n, B n)) = fun z => ∑' n, Y z (B n) :=
      funext fun z => measure_iUnion hd hm
    rw [he]
    exact Measurable.tsum ih

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.vague_open
#print axioms Manuscript.Mesh.open_measurable

