import checks.EnergyDifference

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

def sink (a : ℝ) (u : SpaceTime) (t x : ℝ) :=
  StableHeat.W a (x/√t)/t * u t x

lemma charge_identity (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (hf : Measurable f) :
    toll (StableHeat.W a) (renorm s f) =
      ∫ x, StableHeat.W a (x/√s) * (f x^2/Heat.K s x) := by
  let φ := fun x => StableHeat.W a (x/√s) * (f x/Heat.K s x)^2
  have hk : Measurable (Heat.K s) := slice K_meas s
  have hm : Measurable φ := ((Sobolev.potential_bound ha).continuous.measurable.comp
    (measurable_id.div_const _)).mul ((hf.div hk).pow_const (2:ℕ))
  have he : toll (StableHeat.W a) (renorm s f) = P s φ 0 := by
    simp only [P,zero_add,φ,mul_div_cancel_left₀ _ (sqrt_pos_of_pos hs).ne',toll,renorm]
  rw [he,P_density hm hs]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [φ]
  rw [sub_zero]
  have := K_pos hs x
  field_simp

lemma sink_integral (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (hf : Measurable (u s))
    (hm : MemLp (state u s) 2 m) :
    Integrable (fun x => sink a u s x * (2*u s x/Heat.K s x)) ∧
    (∫ x, sink a u s x * (2*u s x/Heat.K s x)) =
      2/s * toll (StableHeat.W a) (state u s) := by
  have hi := (Gap.renorm_mem hs hf).mp hm
  have hw := Sobolev.potential_bound ha
  have h : Integrable (fun x => StableHeat.W a (x/√s) * (u s x^2/Heat.K s x)) := by
    apply (hi.norm.const_mul (StableHeat.W a 0)).mono'
      ((hw.continuous.measurable.comp (measurable_id.div_const _)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw.bound _) (norm_nonneg _)
  have he (x) : sink a u s x * (2*u s x/Heat.K s x) =
      2/s * (StableHeat.W a (x/√s) * (u s x^2/Heat.K s x)) := by
    unfold sink
    ring
  simp_rw [he]
  exact ⟨h.const_mul _,by rw [integral_const_mul,state,charge_identity ha hs hf]⟩

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.sink
#print axioms Manuscript.LinearEstimate.charge_identity
#print axioms Manuscript.LinearEstimate.sink_integral

