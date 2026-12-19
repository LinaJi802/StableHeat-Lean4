import checks.WindowFubini

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Total allowance for the three errors in (4.17): early stopping,
the initial-state screen, and the integrated product drift. -/

abbrev days (l L : ℝ) := (volume : Measure ℝ).restrict (Ioc (l/2+L) (l-1))

def priceLoss (a C b l L : ℝ) :=
  20*l * (∫ t in Ioc 0 L, survival a C b t) / price a b

def allowanceLoss (a C b l L D R p m : ℝ) :=
  (2*l)*p + (entryValue a C b L D R / R)*m + priceLoss a C b l L

lemma days_size (l L) : (days l L).real univ = max (l/2-1-L) 0 := by
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,Real.volume_real_Ioc]
  ring_nf

lemma days_in (l L) : ∀ᵐ u ∂days l L, u ∈ Ioo (l/2+L) (l-1) := by
  unfold days
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

lemma loss_pos (hl : 0 ≤ l) (hb : 1 < b) (a C L) : 0 ≤ priceLoss a C b l L :=
  div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le))
    (price_pos hb a).le

variable {Y L' j dY dL : ℝ → ℝ} {K : ℝ}
namespace WindowControl
variable (H : WindowControl l T c K k Y L' j dY dL)
include H

theorem waste_budget (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hL : 0 ≤ L) (hd : 0 ≤ D) (hr : 0 < R)
    (hi : IntegrableOn (occupation Y L' j) (Ioc (l/2) T)) :
    Budget (days l L) (waste a C b l L D R T Y L' j)
      (allowanceLoss a C b l L D R (earlyFlag l T) (acc l T (occupation Y L' j))) := by
  have hv := (flag_range l T).1
  have ht : (days l L).real univ ≤ l := by
    rw [days_size]
    exact max_le (by linarith [H.large]) H.large
  have he := (Budget.constant (days l L) (show 0 ≤ 2 * earlyFlag l T by positivity)).bigger
    ((mul_le_mul_of_nonneg_right ht (show 0 ≤ 2 * earlyFlag l T by positivity)).trans_eq
      (show l*(2*earlyFlag l T) = 2*l*earlyFlag l T by ring))
  have hp := (H.prior_budget hi L).scale (div_nonneg (entry_range ha hc hb hL hd hr).1.le hr.le)
  refine ((he.add hp).add (H.loss_bound ha hc hb L)).transfer ?_
  exact ae_of_all _ fun u => by dsimp only [waste]; ring

end WindowControl

lemma expected_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I M : Ω → ℝ} (hi : Budget P I x) (hm : Budget P M y)
    (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hd : 0 ≤ D) (hr : 0 < R) :
    Budget P (fun w => allowanceLoss a C b l L D R (I w) (M w))
      (allowanceLoss a C b l L D R x y) := by
  have hv := hi.scale (show 0 ≤ 2*l by positivity)
  have hp := hm.scale (div_nonneg (entry_range ha hc hb hL hd hr).1.le hr.le)
  have hg := Budget.constant P (loss_pos hl hb a C L)
  rw [probReal_univ,one_mul] at hg
  exact (hv.add hp).add hg

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.days_size
#print axioms StableHeat.Growth.Sampling.days_in
#print axioms StableHeat.Growth.Sampling.WindowControl.waste_budget
#print axioms StableHeat.Growth.Sampling.expected_loss

