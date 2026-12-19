import StableHeat.Tilted.Watch

/-! The normalized difference transports every bounded positive test by free heat. -/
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


def Pin (μ η : State) (m₀ ξ : ℝ) :=
  ∀ f, Data f → difference μ η f = m₀*f ξ

lemma Pin.mass_eq (hp : Pin μ η m₀ ξ) : mass μ - mass η = m₀ := by
  simpa only [difference,eval_one,mul_one] using hp _ (constant_data zero_le_one)

def centerMass (X Y : Path Ω) (T : ℝ) (f : ℝ → ℝ) (s : ℝ) (ω : Ω) :=
  difference (X s ω) (Y s ω) (Heat.P (T-s) f)/capital X Y s ω

omit [IsProbabilityMeasure P] in
lemma Twin.location (H : Twin N μ η X Y u u') (T) (hf : BB f) (hs : 0 ≤ s) :
    Measurable[ℱ s] (centerMass X Y T f s) := by
  have hm := eval_meas (hf.propagate (T-s))
  exact ((hm.comp (H.high.adapted s hs)).sub
    (hm.comp (H.low.adapted s hs))).div (H.cap_read hs)

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma located (hs : s ∈ Icc (0:ℝ) 1) (hf : Data f) (hb : ∀ y, Heat.P (T-s) f y ≤ C) :
    ∀ᵐ ω ∂Q₀, centerMass X Y T f s ω ∈ Icc (0:ℝ) C := by
  filter_upwards [q₀.pos hs,Share.ae H.order] with ω h hω
  exact ⟨div_nonneg (nonneg (hω s hs) (hf.propagate _)) h.le,(div_le_iff₀ h).mpr
    (diff_bound (hω s hs) (hf.toBB.propagate _) hb)⟩

omit [IsProbabilityMeasure P] in
lemma origin (hp : Pin μ η m₀ ξ) (hf : Data f) (T) :
    ∀ᵐ ω ∂Q₀, centerMass X Y T f 0 ω = Heat.P T f ξ := by
  filter_upwards [Share.ae H.high.initial,Share.ae H.low.initial,Share.ae q₀.cap0] with ω h₁ h₂ h₃
  rw [centerMass,h₃,h₁,h₂,sub_zero,hp _ (hf.propagate _),mul_div_cancel_left₀ _ q₀.positive.ne']

lemma placement (hs : s ∈ Icc (0:ℝ) 1) (hf : Data f) (T) (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, centerMass X Y T f s ω ∂Q₀) =
      (∫ ω in A, difference (X s ω) (Y s ω) (Heat.P (T-s) f) ∂P)/m₀ := by
  rw [q₀.restrict hs (H.location T hf.toBB hs.1) hA]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [H.order,H.capital_nn hs] with ω hω hn
  rcases hn.eq_or_lt with e|e
  · obtain ⟨D,hD⟩ := (hf.toBB.propagate (T-s)).bound
    have h := diff_bound (hω s hs) (hf.toBB.propagate _) (C := D)
      (fun y => (le_abs_self _).trans (hD y))
    change 0 = capital X Y s ω at e
    rw [← e,zero_mul]
    exact le_antisymm (nonneg (hω s hs) (hf.propagate _)) (by
      unfold capital at e; rwa [← e,mul_zero] at h)
  · exact mul_div_cancel₀ _ e.ne'

lemma transport (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ T) (hT : T ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (hf : Data f) :
    (∫ ω in A, centerMass X Y T f t ω ∂Q₀) = ∫ ω in A, centerMass X Y T f s ω ∂Q₀ := by
  rw [q₀.placement ⟨hs.trans hle,ht.trans hT⟩ hf T (ℱ.mono hle _ hA),
    q₀.placement ⟨hs,hle.trans (ht.trans hT)⟩ hf T hA,
    H.diff_set hs hle (ht.trans hT) hA (hf.propagate (T-t))]
  have he : Heat.P (t-s) (Heat.P (T-t) f) = Heat.P (T-s) f := by
    ext y
    rw [semigroup hf.toBB (sub_nonneg.mpr hle) (sub_nonneg.mpr ht),show t-s+(T-t) = T-s by ring]
  rw [he]

end Share
end StableHeat.Growth
