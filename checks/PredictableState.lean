import checks.ScoreJump

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Jointly predictable left limits, with the null exceptional
trajectories replaced by zero. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

open Loeb
open scoped Classical

def preState (X : Path Ω) (q : ℝ × Ω) : State :=
  if 0 < q.1 ∧ IsCadlag (fun r => X (max r 0) q.2) then Paper.prior X q.2 q.1 else 0

omit m [IsProbabilityMeasure P] in
lemma pre_eq (hc : IsCadlag (fun r => X (max r 0) w₀)) (hs : 0 < s) :
    preState X (s,w₀) = Paper.prior X w₀ s :=
  by rw [preState,ite_eq_left (show 0 < s ∧ IsCadlag (fun r => X (max r 0) w₀) from ⟨hs,hc⟩)]

omit [IsProbabilityMeasure P] in
theorem predictable_state (H : Segment N μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) :
    Measurable[pred ℱ] (preState X) := by
  let _ := pred ℱ
  let D := {w | IsCadlag (fun r => X (max r 0) w)}
  have hD : MeasurableSet[ℱ 0] D := by
    rw [← compl_compl D]
    exact (N.complete.measurableSet_of_null (ae_iff.mp H.cadlag) _).compl
  let A := Ioi (0:ℝ) ×ˢ D
  have hm : MeasurableSet A := MeasurableSpace.measurableSet_generateFrom ⟨_,_,hD,rfl⟩
  let V (j : ℕ) := A.indicator (fun p : ℝ × Ω => Joint.sample ha μ j X p.1 p.2)
  have hv (j) : Measurable (V j) := (Joint.sample_meas ha μ j H.adapted).indicator hm
  have hl (q : ℝ × Ω) : Tendsto (fun j => V j q) atTop (𝓝 (preState X q)) := by
    by_cases hq : q ∈ A
    · have ht : Tendsto (fun j => Clock.past ha μ j q.1) atTop (𝓝[<] q.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨Clock.past_time ha μ hq.1,
          Eventually.of_forall fun j => (Clock.scheduled ha μ j hq.1).1⟩
      simpa only [V,indicator_of_mem hq,Joint.sample,ite_eq_left (show 0 < q.1 from hq.1),
        preState,ite_eq_left (show 0 < q.1 ∧ IsCadlag (fun r => X (max r 0) q.2) from hq),Function.comp_def]
        using (prior_limit (X := X) (w₀ := q.2) (s := q.1) hq.2 hq.1).comp ht
    simp only [V,indicator_of_notMem hq,preState,
      ite_eq_right (show ¬(0 < q.1 ∧ IsCadlag (fun r => X (max r 0) q.2)) from hq)]
    exact tendsto_const_nhds
  apply measure_meas
  intro f
  exact measurable_of_tendsto_metrizable (fun n => (meval f).comp (hv n))
    (tendsto_pi_nhds.mpr fun q => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hl q) f)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.pre_eq
#print axioms StableHeat.Growth.Sampling.predictable_state

