import checks.PacketTests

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

lemma packet_test_finite (l : Packets) (h : tsupport f.val ⊆ interior (markBox i)) :
    observe f (unpack l) =
      ∑ j ∈ Finset.range (i+1), ∫ p, f.val p ∂(l.val j : Measure StableHeat.Mark) := by
  unfold observe unpack Restart.joinLayers
  rw [integral_sum_measure (packet_integrable l f)]
  exact tsum_eq_sum fun j hj => packet_test_zero l h
    (Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hj)))

lemma packet_test_cont (f : TestFamily positiveSize) (n : ℕ) :
    Continuous fun l : Packets => ∫ p, f.val p ∂(l.val n : Measure StableHeat.Mark) := by
  apply continuous_iff_continuousAt.mpr
  intro l
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (((continuous_apply n).comp continuous_subtypeVal).tendsto l) (markTest f)

theorem unpack_vague : Vague unpack := by
  refine ⟨unpack_region,unpack_finite,fun f => ?_⟩
  obtain ⟨i,hi⟩ := markBox_contains f.property.2.1 f.property.2.2
  simp_rw [fun l => packet_test_finite l hi]
  exact continuous_finsetSum _ fun j _ => packet_test_cont f j

lemma Vague.comp {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {Y : X → Measure StableHeat.Mark} {g : Z → X} (h : Vague Y) (hg : Continuous g) :
    Vague (Y ∘ g) :=
  ⟨fun z => h.region (g z),fun z => h.finite (g z),fun f => (h.tests f).comp hg⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packet_test_finite
#print axioms Manuscript.Mesh.packet_test_cont
#print axioms Manuscript.Mesh.unpack_vague
#print axioms Manuscript.Mesh.Vague.comp

