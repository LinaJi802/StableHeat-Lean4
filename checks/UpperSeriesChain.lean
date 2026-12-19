import checks.UpperMajorant
import checks.SumBandDirect

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def UpperChain (P : Measure Ω) (R : Ω → ℝ) (d e b K : ℝ) : Prop :=
  Summable (highBandTerm P R d b) ∧ Summable (highMajorant e) ∧
  (∫ w in {w | b < R w}, (R w)^d ∂P) ≤ (∑' j, highBandTerm P R d b j) ∧
  (∑' j, highBandTerm P R d b j) ≤ K*b^e*(∑' j, highMajorant e j) ∧
  K*b^e*(∑' j, highMajorant e j) = K*factor 2 e*b^e

theorem upper_chain (hw : Windows P U s Q e C) (hs : 0 < s) (hb : s ≤ b)
    (hd : d < 0) (he : d+Q < 0) :
    UpperChain P U d (d+Q) b (C*2^Q) := by
  have hp := hs.trans_le hb
  have hi := sum_highMajorant he
  have ht (j) : 0 ≤ highBandTerm P U d b j :=
    mul_nonneg (rpow_nonneg (by positivity) _) measureReal_nonneg
  obtain ⟨hj,hj'⟩ := series_comparison hi.summable ht (high_term_comparison hw hs hb d)
  refine ⟨hj,hi.summable,?_,hj',?_⟩
  · refine le_trans (le_of_eq ?_) (upper_series hw.meas hd hp hj)
    rw [← integral_indicator (measurableSet_lt measurable_const hw.meas)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hf : b < U w
    · rw [indicator_of_mem hf,high,ite_eq_left hf]
    rw [indicator_of_notMem hf,high,ite_eq_right hf]
  rw [hi.tsum_eq]; ring

theorem high_series_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    1+Qr a-a < 0 ∧
    ∃ K > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      UpperChain P (amount X Y s h x) (1-a) (1+Qr a-a) b K := by
  obtain ⟨C,hC,hc⟩ := windows_direct hx hy ha hτ
  have he : 1-a+Qr a < 0 := by linarith [Q_lt ha]
  rw [show 1+Qr a-a = 1-a+Qr a by ring]
  exact ⟨he,C*2^Qr a,by positivity,fun s hs h hh b hb x =>
    upper_chain (hc s hs h hh x) (rpow_pos_of_pos hh _) hb (sub_neg.mpr ha.1) he⟩

end Details

end Manuscript

#print axioms Manuscript.Details.upper_chain
#print axioms Manuscript.Details.high_series_bound

