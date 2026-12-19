import StableHeat.Probe.Upper

/-! Integration on the final time band. -/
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
local notation "H₇" => holding B₇ δ (7/8) F F u u'
local notation "H₄" => holding B₄ δ (1/2) F F u u'
include U


lemma exposure (W : Regime a C n z h)
    (hd : δ = first z n) (hr : r = cutoff z n) (he : L = level n) (hF : F = cone a T x)
    (hs : s ≤ l) (hl : l = T-2*late h n) (ht : t = T-late h n)
    (hk : ∀ᵐ w ∂clock P s t, 2*target a C z h < equity u u' w →
      1 ≤ saving n * late h n * K w) :
    inspect H₇ a n T x u' ≤ᵐ[clock P l t] fun w => saving n * (
      2*H₄ w + H₇ w + late h n*(H₇ w*K₇ w) + 2*tax a*late h n*(H₇ w*J₇ w)) := by
  subst δ r L F
  have hi := U.lower (c := 1) ⟨zero_le_one,le_rfl⟩
  simp only [sub_self,zero_mul,add_zero] at hi
  have hm := clock_sub P hs (le_refl t)
  filter_upwards [ae_mono hm U.conditions,ae_mono hm U.meter.nn,ae_mono hm U.main.debit,
    ae_mono hm hi,ae_mono hm hk,clock_time P l t,H.scene (U.old.hs.trans hs) U.old.ht,
    clock_event U.meter.paths l t] with w hw hj hk' h₁ h₂ h₃ h₄ h₅
  have hv : T-w.2 ∈ Icc (late h n) (2*late h n) := by
    constructor <;> linarith only [hl,ht,h₃.1,h₃.2]
  have hp := h₅.2.1 w.2 ⟨hs.trans h₃.1.le,h₃.2⟩
  have he' := W.alternatives (x := x) h₄ hv (fun h => (h₂ h).trans
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (saving_pos _).le W.last_pos.le))) (j :=
      cost a (7/8) (first z n) (cone a T x) u u' w) rfl
  have hq := mul_nonneg (demand_pos a n (W.last_pos.trans_le hv.1)).le
    (h₄.low.pair_nn (cloud_data (T-w.2) x).nn)
  simp only [inspect,rolled]
  exact inspect_le H.ha hw.1 hw.2.1 W.pos.le hp W.last_pos.le hw.2.2 hk' hj
    (exp_le_one_iff.mpr (neg_nonpos.mpr hq)) he'

lemma band (W : Regime a C n z h)
    (hd : δ = first z n) (hr : r = cutoff z n) (he : L = level n) (hF : F = cone a T x)
    (hs : s ≤ l) (hl : l = T-2*late h n) (ht : t = T-late h n)
    (hk : ∀ᵐ w ∂clock P s t, 2*target a C z h < equity u u' w →
      1 ≤ saving n * late h n * K w)
    (hu : expected P B δ 1 F F X Y s ≤ D) :
    Budget (clock P l t) (inspect H₇ a n T x u')
      (late h n*(saving n*(4+2*tax a*exp 1*n)*D)) := by
  have hp := W.last_pos
  have hT : l ≤ t := by linarith only [hp,hl,ht]
  have hf : ∀ v ∈ Icc s t, Absorbs a v F := by
    intro v hv
    rw [hF]
    exact cone_flow H.ha x (by linarith [hv.2])
  have hi := clock_sub P hs (le_refl t)
  have ha := U.aux.wealth hs hT hf ((U.start_le half).trans hu)
  have hb := U.main.wealth hs hT hf ((U.start_le standard).trans hu)
  have hc := (U.main.budget.bigger ((U.start_le standard).trans hu)).smaller hi
  have hn := W.pos
  have hj := ((U.effort W.hn he).bigger
    (mul_le_mul_of_nonneg_left hu (by positivity))).smaller hi
  have ht' := tax_pos H.ha
  have hh := ((((ha.scale (by norm_num : (0:ℝ) ≤ 2)).add hb).add (hc.scale hp.le)).add
    (hj.scale (show 0 ≤ 2*tax a*late h n by positivity))).scale (saving_pos n).le
  refine (hh.mono (inspect_meas U.main.known a n T x H.low.predictable) ?_
    (U.exposure W hd hr he hF hs hl ht hk)).bigger ?_
  · filter_upwards [hb.nn] with w hw; exact mul_nonneg hw (exp_pos _).le
  rw [show t-l = late h n by linarith only [hl,ht]]
  exact le_of_eq (by ring)

end Switch
end StableHeat.Growth
