import checks.MarkExhaustion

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

def packetSet : Set Restart.Layers := {l | ∀ n, l n (closure (markSlice n))ᶜ = 0}

lemma packet_closed : IsClosed packetSet := by
  apply IsSeqClosed.isClosed
  intro v l hv ht n
  exact nonpos_iff_eq_zero.mp (FiniteMeasure.apply_le_of_tendsto_of_isOpen
    ((continuous_apply n).continuousAt.tendsto.comp ht) isClosed_closure.isOpen_compl
      (Eventually.of_forall fun i => (hv i n).le))

abbrev Packets := ↥packetSet

scoped instance packetsPolish : PolishSpace Packets := packet_closed.polishSpace

def unpack (l : Packets) := Restart.joinLayers l.val

lemma packet_ae (l : Packets) (n) :
    ∀ᵐ p ∂(l.val n : Measure StableHeat.Mark), p ∈ closure (markSlice n) := by
  rw [ae_iff]
  change (l.val n : Measure StableHeat.Mark) (closure (markSlice n))ᶜ = 0
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,l.property n,ENNReal.coe_zero]

lemma unpack_region (l : Packets) : ∀ᵐ p ∂unpack l, p ∈ positiveSize :=
  Measure.ae_sum_iff.mpr fun n => (packet_ae l n).mono fun _ hp =>
    markBox_inside n (markShell_inside n hp)

lemma packet_empty (l : Packets) (hK : K ⊆ interior (markBox i)) (hij : i < j) :
    (l.val j : Measure StableHeat.Mark) K = 0 :=
  measure_mono_null (show K ⊆ (closure (markSlice j))ᶜ from
    fun _ hp hx => markShell_outside hij hx (hK hp)) (ae_iff.mp (packet_ae l j))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packet_closed
#print axioms Manuscript.Mesh.unpack_region
#print axioms Manuscript.Mesh.packet_empty

