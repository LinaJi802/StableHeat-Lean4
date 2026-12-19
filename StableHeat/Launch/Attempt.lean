import StableHeat.Launch.Times

/-! A putative small terminal tail fixes a single experiment. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


variable {Q : Mix.Model a} {R' : ℝ}

structure Attempt {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
    (H : Twin N μ η X Y u v) (R S h ξ z : ℝ) (I : Ω → ℝ) (C n T x D : ℝ)
    (K : Ω × ℝ → ℝ) : Prop where
  launch : Launch H R S h ξ z I
  W : Regime a C n z h
  focus : Focus S h ξ T x
  meter : Meter P ℱ S (S+h) K
  chosen : Selected P a (first z n) S h (savingSeed a R D*z) T x I K u v
  price : ∀ᵐ w ∂clock P S (endBand T h n), 2*target a C z h < equity u v w →
    cost a (7/8) (first z n) (cone a T x) u v w ≤ K w ∧
    1 ≤ saving n * late h n * K w

namespace Attempt
variable (U : Attempt H R S h ξ z I C n T x D K)
local notation "δ₀" => first z n
local notation "r₀" => cutoff z n
local notation "s₀" => start T h n
local notation "s₁" => beginBand T h n
local notation "s₂" => endBand T h n
local notation "V₀" => cone a T x
local notation "B₀" => baseWeight I S K
local notation "J₀" => cost a (7/8) δ₀ V₀ u u'
local notation "Z₀" => upperSize a*z
local notation "e₀" => savingSeed a R D*z
local notation "U₀" => roll B₀ (7/8) 1 (level n) r₀ s₀ J₀ (margin δ₀ V₀ X Y s₀)
include U


section
omit [IsProbabilityMeasure P]
lemma activate : S ≤ s₀ := U.W.activation U.focus
lemma ends : s₂ ≤ S+h := (U.W.latest T).le.trans U.focus.upper
lemma span : s₀ ≤ s₂ := (U.W.middle T).trans (U.W.ordered T)
lemma pos : 0 < e₀ := mul_pos (savingSeed_pos H.ha U.launch.hR D) U.W.hz
lemma upper : e₀ ≤ Z₀ :=
  mul_le_mul_of_nonneg_right ((savingSeed_le _ _ _).trans (upper_ge H.ha)) U.W.hz.le

end
lemma before : Book H S s₀ δ₀ 1 V₀ B₀ K :=
  U.meter.base H U.launch.stake U.launch.hs le_rfl U.activate
    (U.span.trans U.ends) U.launch.endTime (U.W.start_lt T) (first_pos U.W.hz n) x

lemma old : Book H s₀ s₂ δ₀ 1 V₀ B₀ K :=
  U.meter.base H U.launch.stake U.launch.hs U.activate U.span
    U.ends U.launch.endTime (U.W.latest T) (first_pos U.W.hz n) x

lemma change : Switch H s₀ s₂ δ₀ (level n) r₀ V₀ B₀ K :=
  ⟨U.old,by have := U.W.pos; unfold level; positivity,cutoff_pos U.W.hz _,U.W.hl⟩

lemma old_le : expected P B₀ δ₀ 1 V₀ V₀ X Y s₀ ≤ Z₀ :=
  U.before.limit.trans (U.launch.capital_bd U.focus U.W K)

omit [IsProbabilityMeasure P] in
lemma debit : Budget (clock P S s₀) (fun w => holding B₀ δ₀ 1 V₀ V₀ u u' w * K w) e₀ := by
  have hh := U.chosen.bound S s₀ le_rfl U.activate (U.W.start_lt _) 1 zero_lt_one
    (fun _ hr => (div_le_one U.W.hh).mpr (by linarith [U.focus.upper,hr.1]))
  simpa only [one_rpow,one_mul] using hh

omit [IsProbabilityMeasure P] in
lemma late_debit : Budget (clock P s₀ s₂) (fun w => holding B₀ δ₀ 1 V₀ V₀ u u' w * K w)
    ((exp (-n))^(9/25:ℝ)*e₀) := by
  refine U.chosen.bound _ _ U.activate U.span (U.W.latest _) _ (exp_pos _) ?_
  intro v hv
  have hh := hv.1
  unfold start at hh
  rw [div_le_iff₀ U.W.hh,mul_comm]
  linarith

lemma conditioned : ∀ᵐ w ∂clock P s₀ s₂, size δ₀ V₀ u u' w ≤ exp (59/50*n)*r₀ ∨ J₀ w ≤ K w := by
  filter_upwards [ae_mono (clock_sub P U.activate le_rfl) U.price,
    H.scene U.old.hs U.old.ht,clock_time P s₀ s₂] with w hw hg ht
  rcases le_or_gt (equity u u' w) (2*target a C z h) with he|he
  · have ht' := ht.2
    unfold endBand at ht'
    exact .inl (U.W.small_gap hg (by linarith : late h n ≤ T-w.2) he x)
  exact .inr (hw he).1

end Attempt
end StableHeat.Growth
