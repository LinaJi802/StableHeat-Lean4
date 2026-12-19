import StableHeat.Roll.Books

/-! The threshold discards at most its size in expectation. -/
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


omit [IsProbabilityMeasure P] in
lemma start_eq (b c) (ω : Ω) (he : r ≤ m₀ ω) :
    asset (roll B b c L r s J₇ m₀) δ b F G X Y s ω =
      asset B δ 1 F G X Y s ω * boost L 0 ^ c := by
  simp only [asset,payout,score,tilt,rpow_one,roll,raiseWeight,acc_start]
  unfold margin at *
  linarith only [congrArg (fun z => B (ω,s) * boost L 0 ^ c *
    exp (-eval (Y s ω) (G s)) * z) (retain_eq he (U.hr.trans_le he) b)]

lemma start_le (hp : Plan b c) :
    expected P (roll B b c L r s J₇ m₀) δ b F F X Y s ≤ expected P B δ 1 F F X Y s := by
  have hr : s ∈ Icc s t := ⟨le_rfl,U.old.le⟩
  refine integral_mono_ae ((U.book hp).asset_int hr) (U.old.asset_int hr) ?_
  filter_upwards [U.old.asset_nn hr] with ω hw
  by_cases he : r ≤ m₀ ω
  · rw [U.start_eq b c _ he]
    exact mul_le_of_le_one_right hw (rpow_le_one (boost_pos _ _).le (boost_initial U.hl).2 hp.nn)
  · refine le_trans (b := 0) ?_ hw
    simp [asset,payout,roll,retain,he]

lemma bound4 : Budget (clock P s t) (fun w => holding B₄ δ (1/2) F F u u' w * K₄ w)
    (expected P B δ 1 F F X Y s) := U.aux.budget.bigger (U.start_le half)

lemma start_ge (hG : Absorbs a t G) (hg : ∀ v ∈ Icc s t, F v ≤ G v)
    (hi : Budget P (fun ω => B (ω,s)) 1) :
    expected P B δ 1 F G X Y s ≤ 2 * expected P B₇ δ (7/8) F G X Y s + r := by
  have hr : s ∈ Icc s t := ⟨le_rfl,U.old.le⟩
  have ht := U.main.start_int hG hg hr
  have hb := (hi.scale U.hr.le)
  rw [mul_one] at hb
  refine le_trans (b := (∫ ω, 2*asset B₇ δ (7/8) F G X Y s ω + r*B (ω,s) ∂P)) ?_ ?_
  · refine integral_mono_ae (U.old.start_int hG hg hr) ((ht.const_mul 2).add hb.int) ?_
    filter_upwards [hi.nn,U.pos] with ω hw hω
    have h₁ : 0 ≤ B (ω,s) := hw
    by_cases he : r ≤ m₀ ω
    · rw [U.start_eq (7/8) 1 ω he,rpow_one]
      have h₂ : 0 ≤ asset B δ 1 F G X Y s ω :=
        mul_nonneg h₁ (mul_nonneg (exp_pos _).le (rpow_nonneg hω.le _))
      linarith only [mul_nonneg U.hr.le h₁,mul_le_mul_of_nonneg_left (boost_initial U.hl).1 h₂]
    · have h₂ := eval_nn (Y s ω) (hG.data ⟨U.old.hs,U.old.le⟩).nn
      have hh := (mul_le_of_le_one_left hω.le (exp_le_one_iff.mpr
        (neg_nonpos.mpr h₂))).trans (le_of_not_ge he)
      simp only [asset,payout,roll,retain,ite_eq_right he,mul_zero,zero_mul,zero_add]
      rw [mul_comm r]
      simpa only [score,tilt,rpow_one] using! mul_le_mul_of_nonneg_left hh h₁
  · rw [integral_add (ht.const_mul 2) hb.int,integral_const_mul]
    exact add_le_add le_rfl hb.le

end Switch
end StableHeat.Growth
