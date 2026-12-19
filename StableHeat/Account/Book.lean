import StableHeat.Account.Rate
import StableHeat.Bands.Budget

/-! Balance for the tilted law, including an arbitrary nonnegative loss rate. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}


def asset (B : Ω × ℝ → ℝ) (δ b : ℝ) (F G : SpaceTime) (X Y : Path Ω) :=
  payout B (score δ b F G X Y)
def holding (B : Ω × ℝ → ℝ) (δ b : ℝ) (F G : SpaceTime) (u v : Density Ω) (w : Ω × ℝ) :=
  B w * current δ b F G u v w
def expected (P : Measure Ω) (B : Ω × ℝ → ℝ) (δ b : ℝ) (F G : SpaceTime)
    (X Y : Path Ω) (r : ℝ) := ∫ ω, asset B δ b F G X Y r ω ∂P

structure Book {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ η : State}
    (_H : Twin N μ η X Y u v) (s t δ b : ℝ) (F : SpaceTime) (B D : Ω × ℝ → ℝ) : Prop where
  hs : 0 ≤ s
  le : s ≤ t
  ht : t ≤ 1
  hd : 0 < δ
  hb : Mode b
  hF : Absorbs a t F
  act : Action P ℱ s t B (fun w => cost a b δ F u v w - D w)
  nn : ∀ᵐ ω ∂P, ∀ r ∈ Icc s t, 0 ≤ B (ω,r)
  debit : 0 ≤ᵐ[clock P s t] D

namespace Book
variable {H : Twin N μ η X Y u u'} (J : Book H s t δ b F B K)
include J

omit [IsProbabilityMeasure P] in
lemma restrict (ha : s ≤ l) (hl : l ≤ r) (hr : r ≤ t) (hf : Absorbs a r F) :
    Book H l r δ b F B K :=
  ⟨J.hs.trans ha,hl,hr.trans J.ht,J.hd,J.hb,hf,J.act.on ha hl hr,
    J.nn.mono fun _ hw _ hm => hw _ (Icc_subset_Icc ha hr hm),
    ae_mono (clock_sub P ha hr) J.debit⟩

omit [IsProbabilityMeasure P] in
lemma current_nn : 0 ≤ᵐ[clock P s t] holding B δ b F F u u' := by
  filter_upwards [H.scene J.hs J.ht,clock_time P s t,clock_event J.nn s t] with w hw hr hn
  have hf := J.hF.data ⟨J.hs.trans hr.1.le,hr.2⟩
  exact mul_nonneg (hn _ (Ioc_subset_Icc_self hr))
    (tilt_pos b J.hd (hw.nn hf) _).le

omit [IsProbabilityMeasure P] in
lemma known : Measurable (holding B δ b F F u u') :=
  (Multiplier.meas J.act).mul (current_meas δ b J.hF.1 J.hF.1 H.high.predictable H.low.predictable)

omit [IsProbabilityMeasure P] in
lemma asset_nn (hr : r ∈ Icc s t) : 0 ≤ᵐ[P] asset B δ b F F X Y r := by
  filter_upwards [J.nn,H.order] with ω hw ho
  exact mul_nonneg (hw _ hr) (tilt_pos b J.hd (nonneg
    (ho r (Icc_subset_Icc J.hs J.ht hr)) (J.hF.data ⟨J.hs.trans hr.1,hr.2⟩)) _).le

omit [IsProbabilityMeasure P] in
lemma exp_nn (hr : r ∈ Icc s t) : 0 ≤ expected P B δ b F F X Y r :=
  integral_nonneg_of_ae (J.asset_nn hr)

lemma asset_int (hr : r ∈ Icc s t) : Integrable (asset B δ b F F X Y r) P :=
  Multiplier.pay_int J.act hr
    ((H.driver J.hF J.hF (fun _ _ => le_rfl) J.hs J.le J.ht le_rfl J.hb J.hd).endpoint hr)

lemma formula (hG : Absorbs a t G) (hg : ∀ r ∈ Icc s t, F r ≤ G r)
    {φ : ℝ → ℝ} (hm : Measurable φ) (hn : ∀ r ∈ Ioc s t, 0 ≤ φ r)
    (hi : IntegrableOn φ (Ioc s t)) :
    Increment P s t (fun w => discount t φ w.2 * holding B δ b F G u u' w *
      (K w + bonus a b δ F G u u' w - φ w.2))
      (discount t φ s * expected P B δ b F G X Y s - expected P B δ b F G X Y t) := by
  have hd := H.driver J.hF hG hg J.hs J.le J.ht le_rfl J.hb J.hd
  have hh := hd.product (J.act.mul (discount_action P ℱ J.le hm hn hi) J.le)
  refine Increment.congr ⟨hh.int.neg,by rw [integral_neg',hh.value]⟩ ?_ ?_
  · filter_upwards with w
    simp only [Pi.neg_apply,earning,holding,velocity]
    ring
  · simp only [payout,disc_end,mul_one,expected,asset,← integral_const_mul]
    rw [neg_sub]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)

lemma basic : Increment P s t (fun w => holding B δ b F F u u' w * K w)
    (expected P B δ b F F X Y s - expected P B δ b F F X Y t) := by
  have h := J.formula J.hF (fun _ _ => le_rfl) (φ := fun _ => 0) measurable_const
    (fun _ _ => le_rfl) (integrable_zero _ _ _)
  simpa only [bonus,no_fee,add_zero,sub_zero,discount,integral_zero,neg_zero,exp_zero,one_mul] using! h

lemma limit : expected P B δ b F F X Y t ≤ expected P B δ b F F X Y s := by
  rw [← sub_nonneg,← J.basic.value]
  exact integral_nonneg_of_ae (by
    filter_upwards [J.current_nn,J.debit] with w h k
    exact mul_nonneg h k)

lemma budget : Budget (clock P s t) (fun w => holding B δ b F F u u' w * K w)
    (expected P B δ b F F X Y s) :=
  ⟨by
    filter_upwards [J.current_nn,J.debit] with w h k
    exact mul_nonneg h k,
    J.basic.int,J.basic.value.trans_le (sub_le_self _ (J.exp_nn ⟨J.le,le_rfl⟩))⟩

end Book
end StableHeat.Growth

