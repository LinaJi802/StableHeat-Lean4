import checks.LastReceipt

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

lemma prior_weight {V : Ω → ℝ} (hm : Measurable[ℱ s] V) :
    Measurable[pred ℱ] (fun q : ℝ × Ω => if s < q.1 then V q.2 else 0) := by
  intro A hA
  have hh : MeasurableSet[pred ℱ] (Ioi s ×ˢ (V ⁻¹' A)) :=
    MeasurableSpace.measurableSet_generateFrom ⟨s,V ⁻¹' A,hm hA,rfl⟩
  have he : MeasurableSet[pred ℱ] {q : ℝ × Ω | s < q.1} := past_time ℱ measurableSet_Ioi
  by_cases h : 0 ∈ A
  · convert hh.union he.compl using 1
    ext q
    by_cases hi : s < q.1 <;> simp [hi,h]
  · convert hh using 1
    ext q
    by_cases hi : s < q.1 <;> simp [hi,h]

def tagged (W : Ω → ℝ) (s : ℝ) (τ : Ω → ℝ) (J : Fee Ω) (q : Ω × Mark) :=
  W q.1 * onBand s τ J q

lemma tagged_mark (hw : Measurable[ℱ s] W) (hc : Cutoff ℱ T τ)
    (hj : MarkReal ℱ J) : MarkReal ℱ (tagged W s τ J) := by
  have hp : Earlier ℱ (fun t w => if s < t then W w else 0) := prior_weight hw
  convert hp.mark.mul (hc.mark hj) using 1
  funext q
  by_cases h : s < q.2.1 <;> by_cases h' : q.2.1 ≤ τ q.1 <;>
    simp [tagged,onBand,pastValue,paidUntil,after,h,h']

lemma tagged_int (hw : Weight ℱ Q s W) (hc : Cutoff ℱ T τ)
    (hi : Integrable J (roll Q a 0 T)) :
    Integrable (tagged W s τ J) (roll Q a 0 T) := by
  have ht : Integrable (paidUntil τ J) (roll Q a 0 T) := by
    rw [← active_fee]
    exact (hc.active Q).carry le_rfl le_rfl hi
  apply hw.lift
  rw [onBand,← after_cut]
  have he : after s (paidUntil τ J) = {q : Ω × Mark | s < q.2.1}.indicator (paidUntil τ J) := by
    funext q
    by_cases h : s < q.2.1 <;> simp [after,indicator,h]
  rw [he]
  exact ht.indicator (measurable_snd.fst measurableSet_Ioi)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.prior_weight
#print axioms StableHeat.Growth.Sampling.Quadratic.tagged_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.tagged_int

