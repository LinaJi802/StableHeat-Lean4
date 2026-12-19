import checks.PacketSpace

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
open scoped BoundedContinuousFunction
variable {f : TestFamily positiveSize}

theorem unpack_finite (l : Packets) : FiniteInside positiveSize (unpack l) := by
  intro K hc hk
  obtain ⟨i,hi⟩ := markBox_contains hc hk
  rw [unpack,Restart.joinLayers,Measure.sum_apply _ hc.measurableSet,
    tsum_eq_sum (s := Finset.range (i+1)) (fun j hj => packet_empty l hi
      (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hj))))]
  exact (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _).lt_top

def markTest (f : TestFamily positiveSize) : StableHeat.Mark →ᵇ ℝ := by
  have hc := f.property.2.1.isCompact_range f.property.1
  have hC := hc.isBounded.exists_norm_le
  exact BoundedContinuousFunction.ofNormedAddCommGroup f.val f.property.1 hC.choose
    (fun x => hC.choose_spec _ (mem_range_self x))

lemma markTest_apply (p : StableHeat.Mark) : markTest f p = f.val p := rfl

lemma packet_integrable (l : Packets) (f : TestFamily positiveSize) :
    Integrable f.val (unpack l) := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f.val)).mp
  have : IsFiniteMeasure ((unpack l).restrict (tsupport f.val)) :=
    isFiniteMeasure_restrict.mpr (unpack_finite l _ f.property.2.1 f.property.2.2).ne
  exact (markTest f).integrable ((unpack l).restrict (tsupport f.val))

lemma packet_test_zero (l : Packets) (h : tsupport f.val ⊆ interior (markBox i)) (hij : i < j) :
    (∫ p, f.val p ∂(l.val j : Measure StableHeat.Mark)) = 0 := by
  rw [← integral_zero (μ := (l.val j : Measure StableHeat.Mark)) (G := ℝ)]
  refine integral_congr_ae ((packet_ae l j).mono fun p hp => ?_)
  exact image_eq_zero_of_notMem_tsupport fun hx => markShell_outside hij hp (h hx)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.unpack_finite
#print axioms Manuscript.Mesh.markTest_apply
#print axioms Manuscript.Mesh.packet_integrable
#print axioms Manuscript.Mesh.packet_test_zero

