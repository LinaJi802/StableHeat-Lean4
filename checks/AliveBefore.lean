import checks.HeldTrace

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

def alive (τ : Ω → ℝ) (s : ℝ) (w : Ω) : ℝ := if τ w ≤ s then 0 else 1
def still (τ : Ω → ℝ) (s : ℝ) (w : Ω) : ℝ := if s ≤ τ w then 1 else 0

lemma Cutoff.active (hc : Cutoff ℱ T τ) (Q : Measure Ω) :
    Trace Q ℱ T (alive τ) (still τ) := by
  refine ⟨⟨1,ae_of_all _ fun w s _ => ?_⟩,fun s _ => ?_,?_,ae_of_all _ fun w s _ => ?_,
    ae_of_all _ fun w s _ => ?_⟩
  · unfold alive
    split <;> norm_num
  · exact Measurable.ite (hc.le s) measurable_const measurable_const
  · let _ := pred ℱ
    exact Measurable.ite hc.predictable measurable_const measurable_const
  · apply tendsto_const_nhds.congr'
    unfold alive
    by_cases h : τ w ≤ s
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ite_eq_left h,ite_eq_left (h.trans ht.1)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp h))] with t ht
      rw [ite_eq_right h,ite_eq_right (not_le.mpr ht)]
  · apply tendsto_const_nhds.congr'
    unfold alive still
    by_cases h : s ≤ τ w
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ite_eq_left h,ite_eq_right (not_le.mpr ((show t < s from ht).trans_le h))]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (not_le.mp h))] with t ht
      rw [ite_eq_right h,ite_eq_left (le_of_lt ht)]

omit m in
lemma active_fee (τ : Ω → ℝ) (J : Fee Ω) :
    (fun q => pastValue (still τ) q * J q) = paidUntil τ J := by
  funext q
  unfold pastValue still paidUntil
  split <;> simp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Cutoff.active
#print axioms StableHeat.Growth.Sampling.Quadratic.active_fee

