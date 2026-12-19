import StableHeat.Account.Book

/-! A one-sided estimate under any larger backward test. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}


lemma Scene.higher (hs : Scene f g) (hF : Data V) (hG : Data W) (h : V ≤ W) :
    pair g V ≤ pair g W :=
  integral_mono (hs.low.integral hF.toBB) (hs.low.integral hG.toBB)
    fun y => mul_le_mul_of_nonneg_left (h y) (hs.low.nn _)

lemma tilt_anti (hd : 0 < δ) (b) (hx : 0 ≤ x) (hy : y ≤ z) :
    tilt δ b x z ≤ tilt δ b x y :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hy)) (rpow_nonneg (gap_pos hd hx).le _)

structure Payment (a b s t : ℝ) (F G : SpaceTime) (m : ℝ → ℝ) : Prop where
  meas : Measurable m
  nn : ∀ r ∈ Ioc s t, 0 ≤ m r
  int : IntegrableOn m (Ioc s t)
  cover : ∀ r ∈ Ioc s t, ∃ C, (∀ y, G r y^(a-1)-F r y^(a-1) ≤ C) ∧ b*C ≤ m r

namespace Book
variable {H : Twin N μ η X Y u u'} (J : Book H s t δ b F B K)
include J

lemma test_le (hG : Absorbs a t G) (hg : ∀ r ∈ Icc s t, F r ≤ G r)
    (hp : Payment a b s t F G f) :
    discount t f s * expected P B δ b F G X Y s - expected P B δ b F G X Y t ≤
      ∫ w, holding B δ b F F u u' w * K w ∂clock P s t := by
  have hf := J.formula hG hg hp.meas hp.nn hp.int
  rw [← hf.value]
  refine integral_mono_ae hf.int J.basic.int ?_
  filter_upwards [H.scene J.hs J.ht,clock_event J.nn s t,clock_time P s t,J.debit] with w hw hn hr hk
  have ht' : w.2 ∈ Icc 0 t := ⟨J.hs.trans hr.1.le,hr.2⟩
  have hm := hg _ (Ioc_subset_Icc_self hr)
  have hV := J.hF.data ht'
  have hW := hG.data ht'
  obtain ⟨C,hc,hC⟩ := hp.cover _ hr
  have he : bonus a b δ F G u u' w ≤ f w.2 :=
    (hw.premium_bound H.ha hV hW hm J.hb J.hd hc).2.2.trans hC
  have h₁ := hw.nn hV
  have h₂ := hn _ (Ioc_subset_Icc_self hr)
  have h₃ : 0 ≤ holding B δ b F G u u' w :=
    mul_nonneg h₂ (tilt_pos _ J.hd h₁ _).le
  have h₄ : holding B δ b F G u u' w ≤ holding B δ b F F u u' w :=
    mul_le_mul_of_nonneg_left (tilt_anti J.hd _ h₁ (hw.higher hV hW hm)) h₂
  exact (mul_le_mul_of_nonneg_left (show K w+bonus a b δ F G u u' w - f w.2 ≤ K w by linarith)
    (mul_nonneg (exp_pos _).le h₃)).trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left h₃ (disc_le hp.nn hr.1.le)).trans h₄) hk)

lemma test_bound (hG : Absorbs a t G) (hg : ∀ r ∈ Icc s t, F r ≤ G r)
    (hp : Payment a b s t F G f) (hu : (∫ w, holding B δ b F F u u' w * K w ∂clock P s t) ≤ C) :
    discount t f s * expected P B δ b F G X Y s - C ≤ expected P B δ b F G X Y t := by
  linarith only [(J.test_le hG hg hp).trans hu]

lemma start_int (hG : Absorbs a t G) (hg : ∀ r ∈ Icc s t, F r ≤ G r) (hr : r ∈ Icc s t) :
    Integrable (asset B δ b F G X Y r) P :=
  Multiplier.pay_int J.act hr
    ((H.driver J.hF hG hg J.hs J.le J.ht le_rfl J.hb J.hd).endpoint hr)

end Book
end StableHeat.Growth
