import checks.QuarterEntry

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q Q' : Windows Ω}
  {u M B K : ℝ}

def Windows.bill (Q : Windows Ω) (l : ℝ) (w : Ω) :=
  debit (l/2) (Q.J w) (Q.T w)

def Windows.lossAt (Q : Windows Ω) (a C b l L : ℝ) (w : Ω) :=
  loss a C b l L (Q.T w) (Q.J w)

lemma Windows.Borel.bill_meas (H : Q.Borel) (l : ℝ) :
    Measurable (Q.bill l) :=
  measurable_interval (F := fun w => consume (Q.J w))
    (measurable_const.add H.cost) measurable_const H.time

omit [MeasurableSpace Ω] in
lemma Windows.Same.bills {w : Ω} {S : ℝ} (H : Windows.Same Q Q' w S)
    (hl : 0 ≤ l) (ht : Q.T w ≤ S) (a C b L : ℝ) :
    Q'.bill l w = Q.bill l w ∧ Q'.lossAt a C b l L w = Q.lossAt a C b l L w := by
  constructor
  · rw [Windows.bill,Windows.bill,H.time,debit,debit]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    rw [consume,consume,H.cost ⟨by linarith [hv.1],hv.2.trans ht⟩]
  funext u
  rw [Windows.lossAt,Windows.lossAt,H.time,loss_eq,loss_eq]
  refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
  rw [lossRateAt,lossRateAt,consume,consume,H.cost ⟨by linarith [hv.1],hv.2.trans ht⟩]

theorem loss_by_bill {j : ℝ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hi : IntegrableOn j (Ioc (l/2) T))
    (hn : ∀ᵐ v ∂volume.restrict (Ioc (l/2) T), 0 ≤ j v) (L) :
    Budget (days l L) (loss a C b l L T j)
      (((∫ t in Ioc 0 L, survival a C b t) / price a b) * debit (l/2) j T) := by
  obtain ⟨hg,he⟩ := kernel_int ha hc (zero_lt_one.trans hb) L
  obtain ⟨hk,hu⟩ := translated_total (consumed_int hi) hg (kernel_meas _ _ _ _)
  have hh u := loss_nn ha hc hb hn L u
  have hl : Integrable (loss a C b l L T j) := hk.div_const _
  refine ⟨ae_of_all _ hh,hl.integrableOn,?_⟩
  refine (setIntegral_le_integral hl (ae_of_all _ hh)).trans_eq ?_
  unfold loss debit
  rw [integral_div,hu,he]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Windows.Borel.bill_meas
#print axioms StableHeat.Growth.Sampling.Windows.Same.bills
#print axioms StableHeat.Growth.Sampling.loss_by_bill

