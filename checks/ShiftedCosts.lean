import checks.BoundedVersion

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure Q']

namespace Shift
variable (S : Shift Q Q' N T ρ ρ' L L₀ I)
include S

omit [IsProbabilityMeasure P] [IsFiniteMeasure Q'] in
lemma weighted_endpoint (hx : Trace Q ℱ T X X₀) (hs : s ∈ Icc (0:ℝ) T)
    (hw : Weight ℱ Q s W) :
    (∫ w, W w * X s w ∂Q') = ∫ w, W w * timesTrack L X s w ∂Q := by
  have hu := hw.mul (hx.weight hs)
  have hh := ((S.mart.trace.weight hs).mul hu).int
  refine (section_expectation S.history hs (S.nn.mono fun _ h => h s hs) hu.past hh).trans ?_
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

omit [IsProbabilityMeasure P] in
lemma endpoint (hx : Trace Q ℱ T X X₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hw : Weight ℱ Q s W) :
    value Q' s t W X = value Q s t W (timesTrack L X) := by
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst,ht⟩
  have hu (r) (hr : r ∈ Icc (0:ℝ) T) (h : s ≤ r) :=
    (hw.later h).mul ((S.mart.trace.mul hx).weight hr)
  have hv (r) (hr : r ∈ Icc (0:ℝ) T) (h : s ≤ r) :=
    (hw.later h).mul (hx.weight hr)
  have hj {r} (hr : r ∈ Icc (0:ℝ) T) (h : s ≤ r) :
      Integrable (fun w => W w * X r w) Q' := by
    obtain ⟨hb,hh⟩ := hv r hr h
    exact Weight.int (ℱ := ℱ) (s := r) ⟨hb,hh.imp fun _ he => S.history.ac.ae_le he⟩
  unfold value move
  simp_rw [mul_sub]
  rw [integral_sub (hj ht' hst) (hj hs' le_rfl),integral_sub
    (hu t ht' hst).int (hu s hs' le_rfl).int,S.weighted_endpoint hx ht' (hw.later hst),
    S.weighted_endpoint hx hs' hw]

omit [IsProbabilityMeasure P] in
lemma cost (hg : MarkReal ℱ G) (hs : 0 ≤ s) (ht : t ≤ T)
    (hw : Weight ℱ Q s W)
    (hi : Integrable (fun q => pastValue L₀ q * G q) (roll Q a s t)) :
    bill Q' a s t W G = bill Q a s t W (fun q => pastValue L₀ q * G q) := by
  let F := fun q : Ω × Mark => (if s < q.2.1 then W q.1 else 0) * G q
  have he (Q : Measure Ω) : F =ᵐ[roll Q a s t] (fun q => W q.1 * G q) := by
    filter_upwards [roll_time Q a s t] with q hq
    simp only [F,ite_eq_left hq.1]
  have hu : (fun q => pastValue L₀ q * F q) =ᵐ[roll Q a s t]
      fun q => W q.1 * (pastValue L₀ q * G q) := by
    filter_upwards [he Q] with q hq
    rw [hq,mul_left_comm]
  have hh := history_real S.history S.mart.trace hs ht (S.old_nn hs ht)
    ((MarkReal.gate hw.past).mul hg) ((hw.lift hi).congr hu.symm)
  exact (integral_congr_ae (he Q').symm).trans (hh.2.trans (integral_congr_ae hu))

end Shift

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.weighted_endpoint
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.endpoint
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.cost

