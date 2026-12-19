import checks.SpatialMomentOnTests
import StableHeat.Bands.Budget

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma test_pair_moment (z : Pair) (hz : z ∈ core) :
    Budget m (fun t => (t * z.fst t)^2) (2 * ‖z.fst‖^2 + 4 * ‖z.snd‖^2) := by
  obtain ⟨φ,hφ,he,hg⟩ := (show inCore z from hz)
  rw [norm_ae he,norm_ae hg]
  have h : Budget m (fun t => (t * φ t)^2) (2 * normSq φ + 4 * normSq (deriv φ)) :=
    ⟨ae_of_all _ fun _ => sq_nonneg _,Gap.square_int (linear_mem hφ),moment_estimate hφ⟩
  refine h.transfer ?_
  filter_upwards [he] with t ht
  rw [ht]

lemma budget_of_limit {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} {g : S → ℝ} {c : ℕ → ℝ}
    (hb : ∀ n, Budget μ (f n) (c n)) (hm : Measurable g) (hn : ∀ t, 0 ≤ g t)
    (he : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hl : Tendsto c atTop (𝓝 C)) : Budget μ g C := by
  refine Budget.of_cap hm (ae_of_all _ hn) (ge_of_tendsto' hl fun n => (hb n).pos) ?_
  let F (n : ℕ) (t : S) := ENNReal.ofReal (f n t)
  have H := lintegral_liminf_le' (f := F) (u := atTop)
    (fun n => (hb n).int.aemeasurable.ennreal_ofReal)
  refine le_trans ?_ (H.trans (le_trans (liminf_le_liminf
    (.of_forall fun n => (hb n).cap)) (ENNReal.tendsto_ofReal hl).liminf_eq.le))
  apply lintegral_mono_ae
  filter_upwards [he] with t ht
  exact (ENNReal.tendsto_ofReal ht).liminf_eq.ge

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.test_pair_moment
#print axioms Manuscript.Sobolev.budget_of_limit

