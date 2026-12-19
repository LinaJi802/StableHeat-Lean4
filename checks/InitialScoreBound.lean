import checks.FirstMomentProfile

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands Jump
open Physical
variable (q : Jump.Tune)

omit m in
lemma profile_bound (X Y : SPDE.Path Ω) (hτ : 0 ≤ τ) (hh : 0 < h)
    (ht : τ+h ≤ T+1) (w : Ω) :
    profile q T X Y τ h w ≤ unitCap T * psiAt X Y τ h w := by
  have hf := sub_slice (state_slice hh (X τ w)).1 (state_slice hh (Y τ w)).1
  have hb := spatial_contraction hf.meas hf.nn (B := SPDE.total _)
    ⟨ae_of_all _ hf.nn,hf.int,le_rfl⟩
  have hc := (hb.scale (unitCap_pos T).le).int
  have hn := (local_budget q T X Y τ hh w).int
  rw [psiAt,← integral_const_mul]
  apply integral_mono hn hc
  intro x
  have hu := ratio_bound (T := T) ⟨add_nonneg hτ hh.le,ht⟩ x
  exact mul_le_mul hu (q.φ_le _ (amount_nn X Y τ hh x w))
    (endpoint_nn q X Y τ h x w) (unitCap_pos T).le

lemma score_first_moment (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (ht : τ+h ≤ T+1) :
    score q T P X Y τ h ≤ unitCap T * psiCost P X Y τ h := by
  obtain ⟨hi,he⟩ := score_eq q T hx hy hτ hh
  rw [he,psiCost,← integral_const_mul]
  exact integral_mono hi ((first_moment hx hy ha hτ hh).int.const_mul _)
    (profile_bound q X Y hτ hh ht)

def holderConstant (a T : ℝ) := unitCap T * firstMomentCap a 1

lemma firstMomentCap_scale (ha : 1 < a) (hu : 0 ≤ B) :
    unitCap T * firstMomentCap a B = holderConstant a T * B^(1/a) := by
  have hp := powerConstant_pos (zero_lt_one.trans ha)
  unfold holderConstant firstMomentCap
  rw [mul_one,← mul_assoc (powerConstant a) 2 B,mul_rpow (by positivity : 0 ≤ powerConstant a * 2) hu]
  ring

lemma holderConstant_nn (ha : 1 < a) (T : ℝ) : 0 ≤ holderConstant a T := by
  have hp := powerConstant_pos (zero_lt_one.trans ha)
  have hn := noiseConstant_pos ha
  have ht := unitCap_pos T
  have hm : 0 ≤ spatialWeight.real univ := measureReal_nonneg
  unfold holderConstant firstMomentCap
  positivity

end Details

end Manuscript

#print axioms Manuscript.Details.profile_bound
#print axioms Manuscript.Details.score_first_moment
#print axioms Manuscript.Details.firstMomentCap_scale
#print axioms Manuscript.Details.holderConstant_nn

