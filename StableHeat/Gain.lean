import StableHeat.Capital.Start

/-! Lemma 4.1. The initial second moment is written without division, against the difference measure. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
universe v

theorem one_interval {a R L : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hr : 0 < R) (hL : 0 < L) :
    ∃ K > 0, ∃ b > 0,
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ b → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun ω => min (K+1) (log (capital X Y 1 ω/z))) (shifted P X Y z) ∧
        L ≤ ∫ ω, min (K+1) (log (capital X Y 1 ω/z)) ∂shifted P X Y z := by
  have hl : 19/10 ≤ a := by
    rw [p,div_lt_iff₀ (sub_pos.mpr ha.1)] at hp
    linarith
  obtain ⟨ε,he,h⟩ := surge.{v} ha hl (lt_max_of_lt_left hr : 0 < max R (exp (2*R)))
  let K := (L+1)/ε
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨b,hb,hv⟩ := h _ (exp_pos (K+1))
  refine ⟨K,hk,b,hb,?_⟩
  intro Ω m P hP ℱ N μ η X Y u u' z H q₀ hz hy h₂
  have hh := hv (q₀.prepared hr h₂ hy) zero_lt_one ⟨q₀.positive,hz⟩
  rw [zero_add,target,one_rpow,mul_one,mul_one] at hh
  have hu := q₀.gain (by positivity : 0 ≤ K+1) hh
  refine ⟨q₀.prob,hu.1,le_trans ?_ hu.2⟩
  rw [add_mul,show K*ε = L+1 from div_mul_cancel₀ _ he.ne']
  linarith

end StableHeat.Growth
