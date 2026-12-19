import StableHeat.Launch.Attempt

/-! Lower bound at the switch before and after changing the exponent. -/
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


lemma initial (hd : Roof a D) (hq : Reach Q R' n)
    (ht : t ∈ Icc s₁ s₂) :
    seed a R D*z ≤ expected P B₀ δ₀ 1 V₀ (backTest a n T x t) X Y S := by
  obtain ⟨hp,_,hc⟩ := U.W.time ht
  have hs := hc.trans (cut_le U.W.pos hp)
  have hi := U.before.start_int (back_absorb H.ha n x hp hs)
    (fun _ hr => back_order H.ha n x hp (hr.2.trans hs)) ⟨le_rfl,U.activate⟩
  have hu := U.launch.stake
  have he : seed a R D*z = ∫ ω, I ω * (seed a R D*z) ∂P := by
    rw [integral_mul_const,hu.one,one_mul]
  rw [he]
  refine integral_mono_ae (hu.int.mul_const _) hi ?_
  filter_upwards [U.launch.order U.W.hh,hu.nn,U.launch.ready] with ω ho hw hr
  simp only [asset,payout,baseWeight,live_start,mul_one]
  rcases (show 0 ≤ I ω from hw).eq_or_lt with h|h
  · simp [← h]
  have hh : (T-t)*exp (tick n) ≤ T-S := by
    have := U.activate; unfold cutTime at hc; linarith
  exact mul_le_mul_of_nonneg_left ((hr h).score_ge U.focus U.W ho U.launch.hR hd hq hp hh) hw

lemma initial_growth (hd : Roof a D) (hq : Reach Q R' n) (hn : Timely a n)
    (ht : t ∈ Icc s₁ s₂) :
    3*e₀ ≤ expected P B₀ δ₀ 1 V₀ (backTest a n T x t) X Y s₀ := by
  obtain ⟨hp,h₁,hc⟩ := U.W.time ht
  have hs := hc.trans (cut_le U.W.pos hp)
  have H₁ := U.W.before hq U.W.hh h₁ (by linarith [U.focus.upper] : T-S ≤ h) U.activate hc hn x
  have he := U.before.test_bound (back_absorb H.ha n x hp hs)
    (fun _ hr => back_order H.ha n x hp (hr.2.trans hs)) H₁.1 U.debit.le
  have hh := mul_le_mul H₁.2 (U.initial hd hq ht)
    (mul_nonneg (seed_pos H.ha U.launch.hR D).le U.W.hz.le)
    (show 0 ≤ discount s₀ (distant a n T) S from (exp_pos _).le)
  have hu : savingSeed a R D ≤ exp (-1)*seed a R D/4 := min_le_right _ _
  linarith only [he,hh,mul_le_mul_of_nonneg_right hu U.W.hz.le]

lemma started (hd : Roof a D) (hq : Reach Q R' n) (hn : Timely a n)
    (hr : exp (-n/100) ≤ savingSeed a R D) (ht : t ∈ Icc s₁ s₂) :
    e₀ ≤ expected P U₀ δ₀ (7/8) V₀ (backTest a n T x t) X Y s₀ := by
  obtain ⟨hp,_,hc⟩ := U.W.time ht
  have hs := hc.trans (cut_le U.W.pos hp)
  have hh : Switch H s₀ t δ₀ (level n) r₀ V₀ B₀ K :=
    ⟨U.old.restrict le_rfl hs ht.2 (cone_flow H.ha x hp),U.change.hl,U.change.hr,U.change.large⟩
  have he := hh.start_ge (back_absorb H.ha n x hp le_rfl)
    (fun _ hv => back_order H.ha n x hp hv.2)
    (U.meter.base_stake U.launch.stake ⟨U.activate,U.span.trans U.ends⟩)
  have hu : r₀ ≤ e₀ := (mul_le_mul_of_nonneg_left hr U.W.hz.le).trans_eq (mul_comm _ _)
  linarith only [he,hu,U.initial_growth hd hq hn ht]

end Attempt
end StableHeat.Growth
