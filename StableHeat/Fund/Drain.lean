import StableHeat.Fund.Stake

/-! The first-moment identity transports all nonnegative adapted charges to the terminal mass. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def drain (I : Ω → ℝ) (s : ℝ) (K : Ω × ℝ → ℝ) (w : Ω × ℝ) :=
  I w.1 * (live s K w * K w)

omit [IsProbabilityMeasure P] in
lemma stake_mul {E : Ω → ℝ} (hp : Stake P ℱ s I) (hm : Measurable E) :
    Measurable (fun ω => I ω*E ω) := hp.meas.mul hm

namespace Meter

omit [IsProbabilityMeasure P] in
lemma live_meas (k : Meter P ℱ s t K) : Measurable (live s K) :=
  (accumulated_meas k.past.meas _).neg.exp

omit [IsProbabilityMeasure P] in
lemma drain_meas (k : Meter P ℱ s t K) (hp : Stake P ℱ s I) : Measurable (drain I s K) :=
  (hp.meas.comp measurable_fst).mul (k.live_meas.mul k.past.meas)

omit [IsProbabilityMeasure P] in
lemma drain_nn (k : Meter P ℱ s t K) (hp : Stake P ℱ s I) : 0 ≤ᵐ[clock P s t] drain I s K := by
  filter_upwards [k.nn,clock_event hp.nn s t] with w hw hi
  exact mul_nonneg hi (mul_nonneg (exp_pos _).le hw)

omit [IsProbabilityMeasure P] in
lemma drain_read (k : Meter P ℱ s t K) (hp : Stake P ℱ s I) (hr : s ≤ r) :
    Measurable[ℱ r] (fun ω => drain I s K (ω,r)) :=
  (hp.advance hr).read.mul ((k.past.integral s r).neg.exp.mul (k.past.read r))

lemma drain_one (k : Meter P ℱ s t K) :
    ∀ᵐ ω ∂P, IntegrableOn (fun r => live s K (ω,r)*K (ω,r)) (Ioc s t) ∧
      (∫ r in Ioc s t, live s K (ω,r)*K (ω,r)) ≤ 1 := by
  filter_upwards [k.expense,(live_mul k).evolve] with ω he hh
  have hi := (hh.int k.le).neg
  refine ⟨?_,he.trans_le (sub_le_self _ (exp_pos _).le)⟩
  exact hi.congr (ae_of_all _ fun r => by simp [neg_mul])

lemma total (k : Meter P ℱ s t K) (hp : Stake P ℱ s I)
    {J : Ω → ℝ} (hm : Measurable J) (hb : Budget P (fun ω => I ω * J ω) C) :
    Budget (clock P s t) (fun w => drain I s K w * J w.1) C := by
  have hd : ∀ᵐ ω ∂P, Budget (volume.restrict (Ioc s t))
      (fun r => drain I s K (ω,r) * J ω) (I ω*J ω) := by
    filter_upwards [k.drain_one,hb.nn,Measure.ae_ae_of_ae_prod k.nn] with ω hh hi hn
    have he : (fun r => drain I s K (ω,r)*J ω) =
        fun r => I ω*J ω*(live s K (ω,r)*K (ω,r)) := by
      funext r; simp only [drain]; ring
    rw [he]
    refine ⟨hn.mono fun _ hr => mul_nonneg hi (mul_nonneg (exp_pos _).le hr),hh.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact mul_le_of_le_one_right hi hh.2
  have hme : Measurable (fun w : Ω × ℝ => drain I s K w * J w.1) :=
    (k.drain_meas hp).mul (hm.comp measurable_fst)
  refine Budget.prod hme ?_ hb hd
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hme)).mpr ?_
  exact hd.mono fun _ hw => hw.nn

lemma exchange (k : Meter P ℱ s t K) (H : Twin N μ η X Y u u') (hp : Stake P ℱ s I)
    (hs : 0 ≤ s) (ht : t ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (drain I s K w * equity u u' w) ∂clock P s t) =
    ∫⁻ w, ENNReal.ofReal (drain I s K w * capital X Y t w.1) ∂clock P s t := by
  have hd := k.drain_meas hp
  have hc := (H.cap_read (hs.trans k.le)).mono (ℱ.le _) le_rfl
  rw [clock,lintegral_prod_symm (fun w : Ω × ℝ => ENNReal.ofReal (drain I s K w * equity u u' w)) (hd.mul H.equity_past.meas).ennreal_ofReal.aemeasurable,
    lintegral_prod_symm (fun w : Ω × ℝ => ENNReal.ofReal (drain I s K w * capital X Y t w.1)) (hd.mul (hc.comp measurable_fst)).ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [swapped_ae (H.equity_eq hs ht),swapped_ae (k.drain_nn hp),
    ae_restrict_mem measurableSet_Ioc] with r hr hn hm
  refine (lintegral_congr_ae ?_).trans (H.cap_weight (hs.trans hm.1.le) hm.2 ht
    (k.drain_read hp hm.1.le) hn)
  exact hr.mono fun ω hw => congrArg (fun x => ENNReal.ofReal (drain I s K (ω,r)*x)) hw

end Meter
end StableHeat.Growth
