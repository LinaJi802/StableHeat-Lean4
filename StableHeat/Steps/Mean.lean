import StableHeat.Steps.Moments
import StableHeat.Chain.Budget

/-! Localizing the conditional mean of the truncated logarithm to a starting event. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


def stepMean (P : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (b s t : ℝ) :=
  P[gainStep X Y b s t | ℱ s]

lemma Twin.step_int (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hb : 0 ≤ b) :
    Integrable (fun ω => capital X Y t ω*gainStep X Y b s t ω) P := by
  have hi := hs.trans hst
  have hm := (H.cap_read hi).mul (H.gain_read hs hst b)
  refine (((H.cap_int ⟨hi,ht⟩).const_mul b).add (H.cap_int ⟨hs,hst.trans ht⟩)).mono'
    (hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [H.capital_nn ⟨hs,hst.trans ht⟩,H.capital_nn ⟨hi,ht⟩] with ω h k
  rw [Real.norm_eq_abs,abs_le]
  change -(b*capital X Y t ω+capital X Y s ω) ≤ _ ∧ _ ≤ b*capital X Y t ω+capital X Y s ω
  constructor
  · exact le_trans (by linarith [mul_nonneg hb k]) (cap_floor hb h k)
  · unfold gainStep capped
    rw [mul_comm b]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) k).trans (le_add_of_nonneg_right h)

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma mean_on (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b)
    (hA : MeasurableSet[ℱ s] A)
    (he : ∀ E, MeasurableSet[ℱ s] E → E ⊆ A → 0 < P.real E →
      c*(∫ ω in E, Mₜ s ω ∂P) ≤ ∫ ω in E, Mₜ t ω*gainStep X Y b s t ω ∂P) :
    ∀ᵐ ω ∂Q₀, ω ∈ A → c ≤ stepMean Q₀ ℱ X Y b s t ω := by
  let _ := q₀.prob
  have hi := (q₀.step_moment hs hst ht hb).1.integrable (by norm_num)
  have hm : Measurable[ℱ s] (stepMean Q₀ ℱ X Y b s t) := stronglyMeasurable_condExp.measurable
  rw [← ae_restrict_iff' (ℱ.le _ _ hA)]
  refine past_le (measurable_const (a := c)) hm (integrable_const _)
    integrable_condExp.integrableOn ?_
  intro E hE
  have hu := hE.inter hA
  rw [Measure.restrict_restrict (ℱ.le _ _ hE),stepMean,setIntegral_condExp (ℱ.le _) hi hu,
    setIntegral_const,smul_eq_mul,q₀.event ⟨hs,hst.trans ht⟩ hu,
    q₀.restrict ⟨hs.trans hst,ht⟩ (H.gain_read hs hst b) (ℱ.mono hst _ hu),
    mul_comm _ c,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ q₀.positive.le
  rcases (measureReal_nonneg (μ := P) (s := E ∩ A)).eq_or_lt with h|h
  · rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)]
    simp
  exact he _ hu inter_subset_right h

lemma mean_floor (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) :
    ∀ᵐ ω ∂Q₀, -1 ≤ stepMean Q₀ ℱ X Y b s t ω := by
  have he (E : Set Ω) (_ : MeasurableSet[ℱ s] E) (_ : E ⊆ univ) (_ : 0 < P.real E) :
      -1*(∫ ω in E, Mₜ s ω ∂P) ≤ ∫ ω in E, Mₜ t ω*gainStep X Y b s t ω ∂P := by
    rw [neg_one_mul,← integral_neg]
    exact setIntegral_mono_ae (H.cap_int ⟨hs,hst.trans ht⟩).neg.integrableOn
      (H.step_int hs hst ht hb).integrableOn (((H.capital_nn ⟨hs,hst.trans ht⟩).and
        (H.capital_nn ⟨hs.trans hst,ht⟩)).mono fun _ h => cap_floor hb h.1 h.2)
  exact (q₀.mean_on hs hst ht hb MeasurableSet.univ he).mono fun _ h => h (mem_univ _)

end Share
end StableHeat.Growth
