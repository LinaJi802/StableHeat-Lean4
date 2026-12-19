import StableHeat.Fund.Drain

/-! A continuous penalty above a mass threshold. Its total expected cost is paid for by the terminal upper tail. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def upperPart (C x : ℝ) := if C ≤ x then x else 0
lemma part_nn (hc : 0 ≤ C) (x : ℝ) : 0 ≤ upperPart C x := by
  unfold upperPart; split <;> linarith
lemma part_le (C : ℝ) (hx : 0 ≤ x) : upperPart C x ≤ x := by
  unfold upperPart; split <;> linarith
lemma part_add (hc : 0 ≤ C) (x) : x ≤ upperPart C x + C := by
  unfold upperPart; split <;> linarith
lemma part_meas (C) : Measurable (upperPart C) := by
  unfold upperPart; exact Measurable.ite (measurableSet_le measurable_const measurable_id')
    measurable_id' measurable_const

def gate (D N : ℝ) (u v : Density Ω) (w : Ω × ℝ) := N*upperPart D (equity u v w)
def win (P : Measure Ω) (I : Ω → ℝ) (X Y : Path Ω) (t C : ℝ) :=
  ∫ ω, I ω * upperPart C (capital X Y t ω) ∂P

namespace Twin

lemma gate_meter (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hd : 0 ≤ D) (hn : 0 ≤ n) : Meter P ℱ s t (gate D n u u') := by
  have hp : Past ℱ (gate D n u u') :=
    measurable_const.mul ((part_meas D).comp H.equity_past)
  refine ⟨hst,hp,ae_of_all _ fun _ => mul_nonneg hn (part_nn hd _),
    ((H.equity_int hs ht).const_mul n).mono' hp.meas.aestronglyMeasurable ?_⟩
  filter_upwards [H.equity_nn hs ht] with w hw
  rw [gate,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (part_nn hd _))]
  exact mul_le_mul_of_nonneg_left (part_le D hw) hn

lemma win_budget (H : Twin N μ η X Y u u') (hp : Stake P ℱ s I) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) :
    Budget P (fun ω => I ω * upperPart C (capital X Y t ω)) (win P I X Y t C) := by
  obtain ⟨_,hi⟩ := hp.bound
  have hm := (part_meas C).comp ((H.cap_read ht.1).mono (ℱ.le _) le_rfl)
  refine ⟨hp.nn.mono fun _ hh => mul_nonneg hh (part_nn hc _),
    bounded_mul ((H.cap_int ht).mono' hm.aestronglyMeasurable ?_) hp.meas hi,le_rfl⟩
  filter_upwards [H.capital_nn ht] with ω hw
  change ‖upperPart C (capital X Y t ω)‖ ≤ capital X Y t ω
  rw [Real.norm_eq_abs,abs_of_nonneg (part_nn hc _)]
  exact part_le _ hw

end Twin

namespace Meter

lemma unit (k : Meter P ℱ s t K) (hp : Stake P ℱ s I) : Budget (clock P s t) (drain I s K) 1 := by
  simpa only [mul_one] using! k.total hp (measurable_const (a := (1:ℝ)))
    (show Budget P (fun ω => I ω * 1) 1 by simpa using hp.budget)

lemma convert_charge (k : Meter P ℱ s t K) (H : Twin N μ η X Y u u') (hp : Stake P ℱ s I)
    (hs : 0 ≤ s) (ht : t ≤ 1)
    (he : Budget (clock P s t) (fun w => drain I s K w * capital X Y t w.1) C) :
    Budget (clock P s t) (fun w => drain I s K w * equity u u' w) C :=
  Budget.of_cap ((k.drain_meas hp).mul H.equity_past.meas)
    (by filter_upwards [k.drain_nn hp,H.equity_nn hs ht] with w hh hk; exact mul_nonneg hh hk)
    he.pos ((k.exchange H hp hs ht).trans_le he.cap)

lemma terminal (k : Meter P ℱ s t K) (H : Twin N μ η X Y u u') (hp : Stake P ℱ s I)
    (hs : 0 ≤ s) (ht : t ≤ 1) (hc : 0 ≤ C) :
    Budget (clock P s t) (fun w => drain I s K w * equity u u' w)
      (win P I X Y t C + C * ∫ w, drain I s K w ∂clock P s t) := by
  have hi := k.unit hp
  have hh := (H.cap_read (hs.trans k.le)).mono (ℱ.le _) le_rfl
  have hu := k.total hp ((part_meas C).comp hh) (H.win_budget hp ⟨hs.trans k.le,ht⟩ hc)
  have hj : Budget (clock P s t) (drain I s K) (∫ w, drain I s K w ∂clock P s t) :=
    ⟨hi.nn,hi.int,le_rfl⟩
  refine k.convert_charge H hp hs ht ((hu.add (hj.scale hc)).mono
    ((k.drain_meas hp).mul (hh.comp measurable_fst)) ?_ ?_)
  · filter_upwards [hi.nn,clock_event (H.capital_nn ⟨hs.trans k.le,ht⟩) s t] with w hw hv
    exact mul_nonneg hw hv
  · filter_upwards [hi.nn] with w hw
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left (part_add hc (capital X Y t w.1)) hw]

lemma exit (k : Meter P ℱ s t (gate (2*C) n u u')) (H : Twin N μ η X Y u u')
    (hp : Stake P ℱ s I) (hs : 0 ≤ s) (ht : t ≤ 1) (hc : 0 ≤ C) :
    Budget (clock P s t) (fun w => drain I s (gate (2*C) n u u') w * equity u u' w)
      (2 * win P I X Y t C) := by
  have hh := k.terminal H hp hs ht hc
  have hi := k.unit hp
  have he := integral_mono_ae (hi.int.const_mul (2*C)) hh.int (by
    filter_upwards [hi.nn] with w hw
    by_cases h : 2*C ≤ equity u u' w
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h hw
    · simp [drain,gate,upperPart,h])
  rw [integral_const_mul] at he
  exact ⟨hh.nn,hh.int,by linarith only [he,hh.le]⟩

end Meter
end StableHeat.Growth
