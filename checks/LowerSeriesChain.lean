import checks.LowerMajorant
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

def LowerChain (P : Measure Ω) (R : Ω → ℝ) (s Q d b K : ℝ) : Prop :=
  Summable (lowBandTerm P R d b) ∧ Summable (lowMajorant s Q d b) ∧
  (∫ w in {w | R w ≤ b}, (R w)^d ∂P) ≤ (∑' j, lowBandTerm P R d b j) ∧
  (∑' j, lowBandTerm P R d b j) ≤ K*(∑' j, lowMajorant s Q d b j) ∧
  K*(∑' j, lowMajorant s Q d b j) ≤ K*lowFactor Q d*(b^(d+Q)+s^(Q+d/2)*b^(d/2)) ∧
  K*lowFactor Q d*(b^(d+Q)+s^(Q+d/2)*b^(d/2)) ≤ 2*K*lowFactor Q d*b^(d+Q)

theorem lower_chain (hw : Windows P U s Q e C) (hn : ∀ w, 0 ≤ U w)
    (hs : 0 < s) (hb : s ≤ b) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hd : 0 < d) (hl : ∀ t ≥ (1:ℝ), (1+log t)^e ≤ L*t^(d/2)) :
    LowerChain P U s Q d b (C*L) := by
  have hp := hs.trans_le hb
  obtain ⟨hi,hi'⟩ := sum_lowMajorant hs hp hQ hd
  have ht (j) : 0 ≤ lowBandTerm P U d b j :=
    mul_nonneg (rpow_nonneg (by positivity) _) measureReal_nonneg
  obtain ⟨hj,hj'⟩ := series_comparison hi ht (C := C*L)
    fun j => low_term_comparison hw hs hQ hC hL hd hl (by positivity)
  have hh : 0 ≤ C*L := mul_nonneg hC (zero_le_one.trans hL)
  refine ⟨hj,hi,?_,hj',?_,?_⟩
  · refine le_trans (le_of_eq ?_) (lower_series hw.meas hd hp hj)
    rw [← integral_indicator (measurableSet_le hw.meas measurable_const)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hf : U w ≤ b
    · rw [indicator_of_mem hf,low_eq hd (hn _) hf]
    rw [indicator_of_notMem hf,low,ite_eq_right (fun h => hf h.2)]
  · exact (mul_le_mul_of_nonneg_left hi' hh).trans_eq (by ring)
  have hk : 0 ≤ lowFactor Q d := le_max_of_le_right
    (factor_pos (rpow_lt_one (by norm_num) (by norm_num) (half_pos hd))).le
  have hx : s^(Q+d/2)*b^(d/2) ≤ b^(d+Q) := by
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow hs.le hb
      (by positivity : 0 ≤ Q+d/2)) (rpow_nonneg hp.le (d/2))).trans_eq ?_
    rw [← rpow_add hp,show Q+d/2+d/2 = d+Q by ring]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) (mul_nonneg hh hk)).trans_eq (by ring)

theorem low_series_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hd : 0 < d) :
    ∃ K > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      LowerChain P (amount X Y s h x) (h^γ a) (Qr a) d b K := by
  obtain ⟨C,hC,hc⟩ := windows_direct hx hy ha hτ
  obtain ⟨L,hL,hl⟩ := log_power (Geometric.time_pos ha) (half_pos hd)
  have he : 1 ≤ L := by simpa using hl 1 le_rfl
  exact ⟨C*L,mul_pos hC hL,fun s hs h hh b hb x => lower_chain
    (hc s hs h hh x) (amount_nn _ _ _ hh _) (rpow_pos_of_pos hh _) hb (Q_pos ha).le hC.le he hd hl⟩

end Details

end Manuscript

#print axioms Manuscript.Details.lower_chain
#print axioms Manuscript.Details.low_series_bound

