import checks.StateLimits

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE
variable {μ ν : SPDE.State} {t s x y T : ℝ} {q : ℚ} {n : ℕ} {φ ψ : ℝ → ℝ}
  {f : ℝ → SPDE.State} {S : Set ℝ} {l : Filter ℝ}

def AllSnapshots (f : ℝ → SPDE.State) := ∀ n : ℕ, Snapshots f n

lemma AllSnapshots.right (h : AllSnapshots f) (ht : 0 ≤ t) :
    Tendsto f (rightAE t) (𝓝 (approach f t)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (h n).right ht hn

lemma AllSnapshots.left (h : AllSnapshots f) (ht : 0 < t) :
    ∃ μ, Tendsto f (leftAE t) (𝓝 μ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact (h n).left ht hn

lemma AllSnapshots.transfer (h : AllSnapshots f) (hl : l ≤ 𝓝 t)
    (he : ∀ᶠ r in l, 0 ≤ r ∧ S ∈ rightAE r)
    (hz : Tendsto f (𝓝[S] t ⊓ ae (volume : Measure ℝ)) (𝓝 μ)) :
    Tendsto (fun r => approach f (max r 0)) l (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro ψ
  have hu := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hz ψ
  refine tendsto_def.mpr fun A hA => ?_
  obtain ⟨B,hB,hc,hba⟩ := exists_mem_nhds_isClosed_subset hA
  obtain ⟨D,hD,W,hW,hd⟩ := mem_inf_iff.mp (hu hB)
  obtain ⟨U,hU,hb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hD
  filter_upwards [he,hl (eventually_eventually_nhds.mpr hU)] with r hr hr'
  change (∫ x, ψ x ∂(approach f (max r 0) : Measure ℝ)) ∈ A
  rw [max_eq_left hr.1]
  apply hba
  refine hc.mem_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.right hr.1) ψ) ?_
  change (fun s => ∫ x, ψ x ∂(f s : Measure ℝ)) ⁻¹' B ∈ rightAE r
  rw [hd]
  exact inter_mem (mem_of_superset
    (inter_mem (mem_inf_of_left (mem_nhdsWithin_of_mem_nhds hr')) hr.2) hb)
    (mem_inf_of_right hW)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.AllSnapshots.right
#print axioms Manuscript.Mesh.AllSnapshots.left
#print axioms Manuscript.Mesh.AllSnapshots.transfer

