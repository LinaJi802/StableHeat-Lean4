import StableHeat.Launch.Value

/-! Comparison of the lower and upper estimates at the same deterministic time. -/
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


lemma charge : (∫ w, holding U₀ δ₀ (7/8) V₀ V₀ u u' w * due K J₀ J₀ 1 (level n) s₀ w
    ∂clock P s₀ s₂) ≤ 54*exp (-n/200)*Z₀ :=
  U.change.early U.W.pos.le rfl U.conditioned U.late_debit U.upper U.old_le

lemma lower (hd : Roof a D) (hq : Reach Q R' n) (hn : Timely a n)
    (hr : exp (-n/100) ≤ savingSeed a R D) (ht : t ∈ Icc s₁ s₂) :
    exp (-(1+878*tick n))*e₀ - 54*exp (-n/200)*Z₀ ≤
      expected P U₀ δ₀ (7/8) V₀ (backTest a n T x t) X Y t := by
  obtain ⟨hp,h₁,hc⟩ := U.W.time ht
  have hs := hc.trans (cut_le U.W.pos hp)
  have hh := U.change.main.restrict le_rfl hs ht.2 (cone_flow H.ha x hp)
  have he := U.W.after hq U.W.hh h₁
    (by linarith only [U.focus.upper,U.activate] : T-s₀ ≤ h) hc hn x
  have hb := (integral_mono_measure (clock_sub P le_rfl ht.2)
    U.change.main.budget.nn U.change.main.budget.int).trans U.charge
  refine le_trans ?_ (hh.test_bound (back_absorb H.ha n x hp le_rfl)
    (fun _ hv => back_order H.ha n x hp hv.2) he.1 hb)
  exact sub_le_sub_right (mul_le_mul he.2 (U.started hd hq hn hr ht)
    U.pos.le (exp_pos _).le) _

lemma low_point : ∃ t ∈ Ioc s₁ s₂,
    expected P U₀ δ₀ (7/8) V₀ (backTest a n T x t) X Y t ≤ 2*expense a n*Z₀ := by
  have hh := U.change.band U.W rfl rfl rfl rfl (U.W.middle T) rfl rfl
    (ae_mono (clock_sub P U.activate le_rfl) (U.price.mono fun _ hw h => (hw h).2))
    U.old_le
  exact H.sample (U.old.hs.trans (U.W.middle T)) U.W.hh rfl rfl U.change.main.ht U.W.pos
    (mul_pos (upper_pos H.ha) U.W.hz) hh

lemma necessary (hd : Roof a D) (hq : Reach Q R' n) (hn : Timely a n)
    (hr : exp (-n/100) ≤ savingSeed a R D) :
    exp (-(1+878*tick n))*savingSeed a R D ≤
      (54*exp (-n/200)+2*expense a n)*upperSize a := by
  obtain ⟨v,hv,hh⟩ := U.low_point
  have he := (U.lower hd hq hn hr (Ioc_subset_Icc_self hv)).trans hh
  apply (mul_le_mul_iff_left₀ U.W.hz).mp
  linarith only [he]

end Attempt
end StableHeat.Growth
