import checks.GaussianAbsorption

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

/-- The normalized problem with the unperturbed killing potential. -/
structure Killed (a s : ℝ) (u : SpaceTime) extends Subheat s u where
  absorb : ∀ t > s, ∀ x, heat.residual t x ≤ -sink a u t x

namespace Killed
variable (U : Killed a s u)

def restrict (hr : s ≤ r) : Killed a r u :=
  ⟨U.toSubheat.restrict hr,fun t ht => U.absorb t (hr.trans_lt ht)⟩

include U

lemma sink_nn (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (ht : s ≤ t) (x) :
    0 ≤ sink a u t x :=
  mul_nonneg (div_nonneg (Sobolev.potential_pos ha _).le (hs.le.trans ht)) (U.nn _ ht _)

lemma sink_cont (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) :
    ContinuousOn (uncurry (sink a u)) (Ici s ×ˢ univ) := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => z.2 / √z.1) (Ici s ×ˢ univ) :=
    continuous_snd.continuousOn.div continuous_fst.sqrt.continuousOn (fun z hz =>
      (sqrt_pos_of_pos (hs.trans_le hz.1)).ne')
  exact (((Sobolev.potential_bound ha).continuous.comp_continuousOn hc).div
    continuous_fst.continuousOn (fun z hz => (hs.trans_le hz.1).ne')).mul U.heat.cont

theorem sink_slope (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s)
    (hm : MemLp (state u s) 2 m) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, 2/s * toll (StableHeat.W a) (state u s) - ε ≤
      (freeEnergy u s t-energy u t)/(t-s) := by
  obtain ⟨hi,he⟩ := sink_integral ha hs (U.data le_rfl).meas hm
  rw [← he]
  exact U.sink_energy hs hm (U.sink_cont ha hs) (fun _ ht => U.sink_nn ha hs ht)
    U.absorb hi hε

end Killed

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Killed
#print axioms Manuscript.LinearEstimate.Killed.restrict
#print axioms Manuscript.LinearEstimate.Killed.sink_nn
#print axioms Manuscript.LinearEstimate.Killed.sink_cont
#print axioms Manuscript.LinearEstimate.Killed.sink_slope

