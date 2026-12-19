import checks.TimeSides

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

def approach (f : ℝ → SPDE.State) (t : ℝ) := (rightAE t).limUnder f

lemma cluster_value (hc : MapClusterPt μ l f) (hφ : SPDE.Test φ)
    (h : Tendsto (fun t => eval (f t) φ) l (𝓝 x)) :
    eval μ φ = x := by
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hc
  exact tendsto_nhds_unique ((hφ.eval_cont.tendsto μ).comp hu) (h.mono_left hU)

structure Snapshots (f : ℝ → SPDE.State) (T : ℝ) : Prop where
  tight : ∃ K : Set SPDE.State, IsCompact K ∧ ∀ᵐ t ∂Joint.spanTime T, f t ∈ K
  readings : ∀ q n, ∃ g : ℝ → ℝ, IsCadlag g ∧
    (fun t => eval (f t) (rayTest q n)) =ᵐ[Joint.spanTime T] g

theorem Snapshots.side (h : Snapshots f T) [NeBot l] (hl : l ≤ ae (Joint.spanTime T))
    (hs : l ≤ 𝓝[>] t ∨ l ≤ 𝓝[<] t) : ∃ μ, Tendsto f l (𝓝 μ) := by
  obtain ⟨K,hk,he⟩ := h.tight
  have hh := he.filter_mono hl
  obtain ⟨μ,_,hm⟩ := hk.exists_mapClusterPt (f := l) (u := f) (le_principal_iff.mpr hh)
  refine ⟨μ,hk.tendsto_nhds_of_unique_mapClusterPt hh ?_⟩
  intro ν _ hn
  apply determine_state
  intro q n
  obtain ⟨g,hg,hq⟩ := h.readings q n
  have hlim : ∃ x, Tendsto g l (𝓝 x) := by
    rcases hs with hs|hs
    · exact ⟨_,(hg.isRightContinuous t).tendsto.mono_left hs⟩
    obtain ⟨x,hx⟩ := hg.2 t
    exact ⟨x,hx.mono_left hs⟩
  obtain ⟨x,hx⟩ := hlim
  have hu := hx.congr' (hq.filter_mono hl).symm
  exact (cluster_value hn (ray_smooth q n) hu).trans
    (cluster_value hm (ray_smooth q n) hu).symm

lemma Snapshots.right (h : Snapshots f T) (ht : 0 ≤ t) (hT : t < T) :
    Tendsto f (rightAE t) (𝓝 (approach f t)) :=
  tendsto_nhds_limUnder (h.side (rightAE_le ht hT) (Or.inl inf_le_left))

lemma Snapshots.left (h : Snapshots f T) (ht : 0 < t) (hT : t ≤ T) :
    ∃ μ, Tendsto f (leftAE t) (𝓝 μ) :=
  h.side (leftAE_le ht hT) (Or.inr inf_le_left)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cluster_value
#print axioms Manuscript.Mesh.Snapshots.side
#print axioms Manuscript.Mesh.Snapshots.right
#print axioms Manuscript.Mesh.Snapshots.left

