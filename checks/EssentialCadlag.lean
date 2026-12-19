import checks.EssentialExtension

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

theorem AllSnapshots.cadlag (h : AllSnapshots f) : IsCadlag (fun t => approach f (max t 0)) := by
  constructor
  · intro t
    change Tendsto _ (𝓝[>] t) (𝓝 (approach f (max t 0)))
    rcases le_or_gt 0 t with ht|ht
    · rw [max_eq_left ht]
      refine h.transfer (S := Ioi t) nhdsWithin_le_nhds ?_ (h.right ht)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨ht.trans (le_of_lt hr),mem_inf_of_left
        (mem_of_superset self_mem_nhdsWithin (Ioi_subset_Ioi hr.le))⟩
    rw [max_eq_right ht.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr
    rw [max_eq_right (le_of_lt hr)]
  intro t
  rcases lt_or_ge 0 t with ht|ht
  · obtain ⟨μ,hμ⟩ := h.left ht
    refine ⟨μ,h.transfer (S := Iio t) nhdsWithin_le_nhds ?_ hμ⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr hr'
    exact ⟨hr',mem_inf_of_left (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))⟩
  refine ⟨approach f 0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [max_eq_right ((le_of_lt hr).trans ht)]

theorem Snapshots.test (h : Snapshots f T) (hφ : SPDE.Test φ)
    (he : (fun r => eval (f r) φ) =ᵐ[Joint.spanTime T] ψ)
    (hc : IsCadlag ψ) (ht : t ∈ Ico (0:ℝ) T) :
    eval (approach f t) φ = ψ t := by
  have hl := he.filter_mono (rightAE_le ht.1 ht.2)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hφ.eval_cont.tendsto _).comp (h.right ht.1 ht.2))
    ((hc.isRightContinuous t).tendsto.mono_left inf_le_left) hl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.AllSnapshots.cadlag
#print axioms Manuscript.Mesh.Snapshots.test

