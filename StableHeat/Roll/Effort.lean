import StableHeat.Roll.Costs

/-! From scalar estimates to the total predictable cost. -/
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



def size (δ : ℝ) (F : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  gap δ (spread (F w.2) (u w.2 w.1) (v w.2 w.1))
def liquid (B : Ω × ℝ → ℝ) (F : SpaceTime) (v : Density Ω) (w : Ω × ℝ) :=
  B w * exp (-pair (v w.2 w.1) (F w.2))

omit m in
lemma rolled (m₀ : Ω → ℝ) (w : Ω × ℝ) :
    holding (roll B b c L r s J m₀) δ b F F u u' w =
      liquid B F u' w * chip b c r (m₀ w.1) (size δ F u u' w) L (accumulated s J w) := by
  unfold holding current tilt roll raiseWeight size liquid chip
  ring

omit m in
lemma ready (w : Ω × ℝ) :
    holding B δ 1 F F u u' w = liquid B F u' w * size δ F u u' w := by
  simp only [holding,current,tilt,rpow_one,liquid,size,mul_assoc]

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
lemma conditions : ∀ᵐ w ∂clock P s t,
    0 < m₀ w.1 ∧ 0 < size δ F u u' w ∧ 0 ≤ liquid B F u' w := by
  filter_upwards [clock_event U.pos s t,H.scene U.old.hs U.old.ht,clock_time P s t,
    clock_event U.old.nn s t] with w hp hw hr hn
  exact ⟨hp,gap_pos U.old.hd (hw.nn (U.old.hF.data ⟨U.old.hs.trans hr.1.le,hr.2⟩)),
    mul_nonneg (hn _ (Ioc_subset_Icc_self hr)) (exp_pos _).le⟩

lemma effort (hn : 1 ≤ n) (hl : L = level n) :
    Budget (clock P s t) (fun w => holding B₇ δ (7/8) F F u u' w * J₇ w)
      (exp 1*n*expected P B δ 1 F F X Y s) := by
  subst L
  have hn' := zero_lt_one.trans_le hn
  have hc : 1-1/n ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hn').mpr hn),sub_le_self _ (by positivity)⟩
  have hp : Plan (7/8) (1-1/n) := .inl ⟨rfl,hc⟩
  have hi := ((U.book hp).budget.bigger (U.start_le hp)).scale (show 0 ≤ exp 1*n by positivity)
  refine hi.mono (U.main.known.mul U.meter.past.meas) ?_ ?_
  · filter_upwards [U.main.current_nn,U.meter.nn] with w hw he; exact mul_nonneg hw he
  · filter_upwards [U.conditions,U.old.debit,U.meter.nn,U.lower hc] with w hw hk hj hi
    have he : cost a (7/8) δ F u u' w/n ≤
        due K (cost a (7/8) δ F u u') (cost a (7/8) δ F u u') (1-1/n) (level n) s w := by
      apply le_trans _ hi
      rw [sub_sub_cancel,one_div,inv_mul_eq_div]
      exact le_add_of_nonneg_left hk
    rw [rolled,rolled]
    have hh := chip_effort hw.1 hw.2.1 hn' hj he r
      (accumulated s (cost a (7/8) δ F u u') w)
    linarith only [mul_le_mul_of_nonneg_left hh hw.2.2]

end Switch
end StableHeat.Growth
