import StableHeat.Force.Late

/-! Uniform control of the expected holdings across a late time band. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


lemma clock_budget (hm : Measurable B) (hc : 0 ≤ C) (hst : s ≤ t)
    (he : ∀ᵐ v ∂volume.restrict (Ioc s t), Budget P (fun ω => B (ω,v)) C) :
    Budget (clock P s t) B ((t-s)*C) := by
  have hb := Budget.full (hm.comp measurable_swap)
    (Budget.constant (volume.restrict (Ioc s t)) hc) (σ := P) he
  rw [measureReal_restrict_apply_univ,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)] at hb
  refine ⟨Measure.measurePreserving_swap.quasiMeasurePreserving.ae hb.nn, hb.int.swap,?_⟩
  rw [clock,integral_prod_symm B hb.int.swap]
  exact (integral_prod _ hb.int).symm.trans_le hb.le

lemma Book.wealth (U : Book H s t δ b F B K) (hl : s ≤ l) (ht : l ≤ t)
    (hf : ∀ r ∈ Icc s t, Absorbs a r F)
    (hc : expected P B δ b F F X Y s ≤ C) :
    Budget (clock P l t) (holding B δ b F F u u') ((t-l)*C) := by
  refine clock_budget U.known ((U.exp_nn ⟨le_rfl,U.le⟩).trans hc) ht ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,swapped_ae
    (H.quote_eq (U.hs.trans hl) U.ht δ b F F)] with r hr he
  have hh : r ∈ Icc s t := Icc_subset_Icc_left hl (Ioc_subset_Icc_self hr)
  have hb : Budget P (asset B δ b F F X Y r) C := ⟨U.asset_nn hh,U.asset_int hh,
    (U.restrict le_rfl hh.1 hh.2 (hf r hh)).limit.trans hc⟩
  exact hb.transfer (he.mono fun _ hw => congrArg (fun z => _ * z) hw.symm)

def inspect (B : Ω × ℝ → ℝ) (a n T x : ℝ) (v : Density Ω) (w : Ω × ℝ) :=
  B w * exp (-(demand a n (T-w.2) * pair (v w.2 w.1) (cloud (T-w.2) x)))

omit [IsProbabilityMeasure P] in
lemma inspect_meas (hb : Measurable B) (a n T x) (hv : Predictable ℱ u') :
    Measurable (inspect B a n T x u') := by
  have hm : Measurable (Function.uncurry (fun w : Ω × ℝ => cloud (T-w.2) x)) := by
    unfold Function.uncurry cloud; fun_prop
  have hd : Measurable (fun w : Ω × ℝ => demand a n (T-w.2)) := by unfold demand; fun_prop
  exact hb.mul (hd.mul (mPair hm (uncurried hv))).neg.exp

def observation (a n t x : ℝ) (y : ℝ) := demand a n t * cloud t x y
def terminal (a n t x : ℝ) (y : ℝ) := infiniteTest a t x y + observation a n t x y

lemma observation_data (a n) (ht : 0 < t) (x) : Data (observation a n t x) :=
  ⟨(cloud_data t x).toBB.scale _,fun _ => mul_nonneg (demand_pos _ _ ht).le
    (cloud_pos _ _ _).le⟩
lemma terminal_data (ha : a ∈ Ioo (1:ℝ) 2) (n) (ht : 0 < t) (x) :
    Data (terminal a n t x) := by
  have hf := infinite_data ha ht x
  have hg := observation_data a n ht x
  exact ⟨hf.toBB.add hg.toBB,fun y => add_nonneg (hf.nn _) (hg.nn _)⟩

end StableHeat.Growth
