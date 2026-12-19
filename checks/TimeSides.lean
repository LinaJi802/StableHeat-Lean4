import checks.MeasurableRays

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

def rightAE (t : ℝ) := (𝓝[>] t) ⊓ ae (volume : Measure ℝ)
def leftAE (t : ℝ) := (𝓝[<] t) ⊓ ae (volume : Measure ℝ)

lemma interval_meets (hx : x < y) (h : Ioo x y ⊆ S) {D : Set ℝ}
    (hd : D ∈ ae volume) : (S ∩ D).Nonempty := by
  by_contra he
  have hf : Ioo x y ⊆ Dᶜ := fun t ht hs => he ⟨t,h ht,hs⟩
  have hg := measure_mono (μ := volume) hf
  rw [Real.volume_Ioo,mem_ae_iff.mp hd] at hg
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).not_ge hg

instance rightAE_ne (t : ℝ) : NeBot (rightAE t) := by
  apply inf_neBot_iff.mpr
  intro S h D hd
  obtain ⟨y,hy,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact interval_meets hy hs hd

instance leftAE_ne (t : ℝ) : NeBot (leftAE t) := by
  apply inf_neBot_iff.mpr
  intro S h D hd
  obtain ⟨x,hx,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  exact interval_meets hx hs hd

lemma rightAE_le (ht : 0 ≤ t) (hT : t < T) : rightAE t ≤ ae (Joint.spanTime T) := by
  intro S hs
  have hu := (ae_restrict_iff' measurableSet_Ioc).mp
    (show ∀ᵐ r ∂Joint.spanTime T, r ∈ S from hs)
  have hl : rightAE t ≤ 𝓝[>] t := inf_le_left
  filter_upwards [hu.filter_mono (show rightAE t ≤ ae volume from inf_le_right),
    hl self_mem_nhdsWithin,hl (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hT))] with r hr h₁ h₂
  exact hr ⟨ht.trans_lt h₁,h₂⟩

lemma leftAE_le (ht : 0 < t) (hT : t ≤ T) : leftAE t ≤ ae (Joint.spanTime T) := by
  intro S hs
  have hu := (ae_restrict_iff' measurableSet_Ioc).mp
    (show ∀ᵐ r ∂Joint.spanTime T, r ∈ S from hs)
  have hl : leftAE t ≤ 𝓝[<] t := inf_le_left
  filter_upwards [hu.filter_mono (show leftAE t ≤ ae volume from inf_le_right),
    hl self_mem_nhdsWithin,hl (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht))] with r hr h₁ h₂
  exact hr ⟨h₂,(show r < t from h₁).le.trans hT⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.interval_meets
#print axioms Manuscript.Mesh.rightAE_le
#print axioms Manuscript.Mesh.leftAE_le

