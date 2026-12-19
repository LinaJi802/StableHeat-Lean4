import StableHeat.Roll.Entry

/-! Three simultaneous balance estimates on the post-switch interval. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {J : Ω × ℝ → ℝ}


namespace Switch
variable (U : Switch H s t δ L r F B K)
local notation "m₀" => margin δ F X Y s
local notation "J₇" => cost a (7/8) δ F u u'
local notation "J₄" => cost a (1/2) δ F u u'
local notation "B₇" => roll B (7/8) 1 L r s J₇ m₀
local notation "B₄" => roll B (1/2) 2 L r s J₇ m₀
local notation "K₇" => due K J₇ J₇ 1 L s
local notation "K₄" => due K J₄ J₇ 2 L s
include U


lemma meter : Meter P ℱ s t J₇ :=
  H.meter U.old.hF U.old.hs U.old.le U.old.ht le_rfl mode7 U.old.hd

omit [IsProbabilityMeasure P] in
lemma ratio : ∀ᵐ w ∂clock P s t, 101/50*J₇ w ≤ J₄ w := by
  filter_upwards [H.scene U.old.hs U.old.ht,clock_time P s t] with w hw hr
  exact hw.ratio H.ha U.large (U.old.hF.data ⟨U.old.hs.trans hr.1.le,hr.2⟩) U.old.hd

lemma lower (hc : c ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂clock P s t, K w + (1-c)*J₇ w ≤ due K J₇ J₇ c L s w := by
  filter_upwards [U.meter.nn] with w hw
  have hh : 0 ≤ leak L s J₇ w := (drag_mem _ _).1
  unfold due reprieve
  linarith only [mul_nonneg (mul_nonneg hc.1 hh) hw]

lemma reserve : ∀ᵐ w ∂clock P s t, K w + 1/50*J₇ w ≤ K₄ w := by
  filter_upwards [U.ratio,U.meter.nn] with w hw hv
  have hh : 0 ≤ leak L s J₇ w := (drag_mem _ _).1
  unfold due reprieve
  linarith only [hw,mul_nonneg hh hv]

lemma debt (hp : Plan b c) :
    0 ≤ᵐ[clock P s t] due K (cost a b δ F u u') J₇ c L s := by
  rcases hp with ⟨rfl,hc⟩|⟨rfl,rfl⟩
  · filter_upwards [U.old.debit,U.meter.nn,U.lower hc] with w hw hh hk
    exact (add_nonneg hw (mul_nonneg (sub_nonneg.mpr hc.2) hh)).trans hk
  · filter_upwards [U.old.debit,U.meter.nn,U.reserve] with w hw hh hk
    exact (add_nonneg hw (mul_nonneg (by norm_num) hh)).trans hk

lemma book (hp : Plan b c) :
    Book H s t δ b F (roll B b c L r s J₇ m₀) (due K (cost a b δ F u u') J₇ c L s) := by
  refine ⟨U.old.hs,U.old.le,U.old.ht,U.old.hd,hp.mode,U.old.hF,?_,?_,U.debt hp⟩
  · have hh := (U.old.act.mul (U.entry hp.mode) U.old.le).mul (Action.lift U.meter L hp.nn) U.old.le
    apply Multiplier.change hh
    intro w
    simp only [Pi.zero_apply,cost,no_cost,roll,due]
    ring
  · filter_upwards [U.old.nn,U.pos] with ω hw hv
    exact fun q hq => mul_nonneg (mul_nonneg (hw _ hq) (retain_nn _ _ hv.le))
      (rpow_nonneg (boost_pos _ _).le _)

lemma main : Book H s t δ (7/8) F B₇ K₇ := U.book standard
lemma aux : Book H s t δ (1/2) F B₄ K₄ := U.book half

end Switch
end StableHeat.Growth
