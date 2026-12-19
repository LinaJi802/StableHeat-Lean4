import StableHeat.Jump.Compensator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)
open SPDE SPDE.Dynkin Bands
variable {f g : ℝ → ℝ} {μ ν : State}

lemma zero_heat_state (hh : 0 < h) (hm : M h x μ = 0) : μ = 0 := by
  have hi : Integrable (heatTest h x) (μ : Measure ℝ) := (heatTest_data hh x).toBB.integrable
  have he := (integral_eq_zero_iff_of_nonneg (heatTest_data hh x).nn hi).mp hm
  have hz : (μ : Measure ℝ) = 0 := by
    refine ae_eq_bot.mp (empty_mem_iff_bot.mp ?_)
    filter_upwards [he] with y hy
    exact ((heat_pos hh x y).ne' hy).elim
  exact Subtype.ext hz

lemma zero_pair_states (hh : 0 < h) (he : M h x μ + M h x ν = 0) :
    μ = 0 ∧ ν = 0 := by
  have h₁ := M_nn hh x μ
  have h₂ := M_nn hh x ν
  exact ⟨zero_heat_state (x := x) hh (by linarith),zero_heat_state (x := x) hh (by linarith)⟩

lemma zero_charges (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (he : Bands.A h x f g = 0) :
    (∀ᵐ y, f y = 0 ∧ g y = 0) ∧ q.charge a h x f g =ᵐ[Geometric.spatial a] 0 ∧
    q.J a h x f g = 0 ∧ q.S a h x f g = 0 := by
  have h₁ := q.charge_zero ha.1 hh hf hg he
  refine ⟨A_zero hh hf hg he,h₁,?_,q.S_zero ha.1 hh hf hg he⟩
  rw [Tune.J,integral_congr_ae h₁]
  simp

end Details

end Manuscript

#print axioms Manuscript.Details.zero_heat_state
#print axioms Manuscript.Details.zero_pair_states
#print axioms Manuscript.Details.zero_charges

