import checks.QuotientMartingale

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

def tiltBy (Q : Measure Ω) (Y : Track Ω) (T : ℝ) : Measure Ω :=
  let R := Q.withDensity (high Y T)
  (R univ)⁻¹ • R

lemma Balance.rescale (h : Balance N Q T ρ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Balance N (c • Q) T ρ := by
  refine ⟨h.time,h.ac.smul_left c,h.meas,fun A hA => ?_,fun A hA g hg => ?_⟩
  · rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_ne_top hc (h.finite A hA)
  rw [lintegral_smul_measure,lintegral_smul_measure,h.swap A hA g hg]

theorem normalize_laplace [IsProbabilityMeasure Q] (hy : Trace Q ℱ T Y Y₀)
    (ht : 0 ≤ T) (hp : ∀ w, 0 < Y T w) :
    let R := Q.withDensity (high Y T)
    R univ = ENNReal.ofReal (∫ w, Y T w ∂Q) ∧ IsFiniteMeasure R ∧
    (R univ)⁻¹ ≠ ∞ ∧ IsProbabilityMeasure (tiltBy Q Y T) := by
  have hi := (hy.weight ⟨ht,le_rfl⟩).int
  have h₀ : 0 < ∫ w, Y T w ∂Q := by
    refine (integral_pos_iff_support_of_nonneg (fun w => (hp w).le) hi).mpr ?_
    rw [show Function.support (Y T) = univ from Set.eq_univ_of_forall (fun w => (hp w).ne'),
      measure_univ]
    norm_num
  have he : (Q.withDensity (high Y T)) univ = ENNReal.ofReal (∫ w, Y T w ∂Q) := by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => (hp w).le)]
    rfl
  have hn : (Q.withDensity (high Y T)) univ ≠ 0 := by rw [he];exact (ENNReal.ofReal_pos.mpr h₀).ne'
  have hf : IsFiniteMeasure (Q.withDensity (high Y T)) := ⟨by rw [he];exact ENNReal.ofReal_lt_top⟩
  refine ⟨he,hf,ENNReal.inv_ne_top.mpr hn,⟨?_⟩⟩
  rw [tiltBy,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Balance.rescale
#print axioms StableHeat.Growth.Sampling.Quadratic.normalize_laplace

