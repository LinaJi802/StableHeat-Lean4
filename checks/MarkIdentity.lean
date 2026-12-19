import checks.TransferProcess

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

lemma from_marks [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ)
    (hm : MarkReal ℱ J) (hk : MarkReal ℱ K)
    (he : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 → J (w,p) = K (w,p)) :
    impulse ρ J =ᵐ[roll Q a 0 T] impulse ρ K := by
  have h₁ := positive_from_marks C₀ le_rfl le_rfl (hm.sub hk) (by
    filter_upwards [he] with w hw p hp hn
    exact sub_nonneg.mpr (hw p hp hn).ge)
  have h₂ := positive_from_marks C₀ le_rfl le_rfl (hk.sub hm) (by
    filter_upwards [he] with w hw p hp hn
    exact sub_nonneg.mpr (hw p hp hn).le)
  rw [impulse_sub] at h₁ h₂
  filter_upwards [h₁,h₂] with q hq hr
  exact le_antisymm (sub_nonneg.mp hr) (sub_nonneg.mp hq)

lemma jump_relation [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ)
    (hl : Process Q N T ρ L L₀ 0 I) (hb : MarkTest ℱ ρ')
    (hj : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      L p.1 w = L₀ p.1 w * (ρ' (w,p)).toReal) :
    ∀ᵐ q ∂roll Q a 0 T, (ρ q).toReal * I q =
      pastValue L₀ q * (((ρ' * ρ) q).toReal - (ρ q).toReal) := by
  have hm := hl.trace.past.mark.mul ((mark_rate hb).sub (MarkReal.const ℱ 1))
  have he := from_marks C₀ hl.points.mark hm (by
    filter_upwards [hl.points.jumps,hj] with w hw hy p hp hn
    rw [← hw p hp hn,hy p hp hn]
    unfold pastValue
    ring)
  filter_upwards [he] with q hq
  rw [Pi.mul_apply,ENNReal.toReal_mul]
  change impulse ρ I q = _
  rw [hq,impulse]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.from_marks
#print axioms StableHeat.Growth.Sampling.Quadratic.jump_relation

