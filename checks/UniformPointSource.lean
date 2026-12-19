import checks.PositiveStripError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}

theorem strip_uniform (I : Input a L f) (hT : 0 < T) :
    TendstoUniformlyOn (fun η z => functionV a (smoothed L η f) z.1 z.2)
      (uncurry (Y a L f)) (𝓝[>] (0:ℝ)) (Ici T ×ˢ univ) := by
  obtain ⟨c,B,h⟩ := strip_error I hT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h₀ : Tendsto (fun d => 2 * (E c d-1) * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [E_zero,sub_self,mul_zero,zero_mul] using!
      (((((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.sub_const 1).const_mul
        2).mul_const B)
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) T ∧ 2 * (E c d-1) * B < ε/2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT),
      h₀.eventually (gt_mem_nhds (half_pos hε))] with d h₁ h₂ h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨d,hd,he⟩ := he.exists
  have h₁ := (point_L1 I.hL hd.1).const_mul (Form.Z / √(T-d))
  rw [mul_zero] at h₁
  filter_upwards [self_mem_nhdsWithin,h₁.eventually (gt_mem_nhds (half_pos hε))] with η hη hi
  rintro ⟨t,x⟩ hu
  rw [dist_comm]
  exact (h d hd η hη t hu.1 x).trans_lt ((add_lt_add he hi).trans_eq (add_halves ε))

theorem mixed_uniform (I : Input a L f) (ht : 0 < t) :
    TendstoUniformly (fun η => functionV a (smoothed L η f) t)
      (Y a L f t) (𝓝[>] (0:ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (strip_uniform I ht) ε hε] with η hη
  exact fun x => hη (t,x) ⟨mem_Ici.mpr (le_refl t),mem_univ _⟩

theorem kernel_uniform (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) :
    TendstoUniformly (fun η => functionV a (point L η) t) (pointV a L t) (𝓝[>] (0:ℝ)) := by
  have h := mixed_uniform (Input.mk ha hL data_zero) ht
  rw [Y_zero] at h
  have e (η : ℝ) : smoothed L η Mix.zero = point L η :=
    funext fun x => add_zero _
  simpa only [e] using h

end Details

end Manuscript

#print axioms Manuscript.Details.strip_uniform
#print axioms Manuscript.Details.mixed_uniform
#print axioms Manuscript.Details.kernel_uniform

