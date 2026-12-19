import checks.TerminalResidual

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

variable (h : StoppedLaw Q N T ρ τ X X₀ D J)
  (g : Comparison Q N T ρ τ X X₀ D U U₀ E I)

include h g in
lemma last_lower (hs : 0 ≤ s) (hw : ∀ᵐ w ∂Q, W w ∈ Icc (0:ℝ) 1)
    (hl : ∀ᵐ w ∂Q, W w ≠ 0 → s < τ w → -C ≤ X (τ w) w) :
    ∃ B, ∀ᵐ w ∂Q, -B ≤ lastPay W s τ X U w := by
  obtain ⟨K,hk⟩ := g.law.trace.bound
  refine ⟨|C|+|K|,?_⟩
  filter_upwards [last_at g W hs,hw,hl,hk] with w he hw' hl' hk'
  rw [he]
  have hb : 0 ≤ |C| + |K| := by positivity
  split
  · rename_i ht
    by_cases hw₀ : W w = 0
    · rw [hw₀,zero_mul]
      exact neg_nonpos.mpr hb
    have hu := (le_abs_self _).trans ((hk' _ (h.cut.range w)).trans (le_abs_self K))
    have hx : -(|C|+|K|) ≤ X (τ w) w - U (τ w) w := by
      linarith [hl' hw₀ ht,le_abs_self C]
    exact (le_mul_of_le_one_left (neg_nonpos.mpr hb) hw'.2).trans
      (mul_le_mul_of_nonneg_left hx hw'.1)
  exact neg_nonpos.mpr hb

include g in
lemma last_offset (W : Ω → ℝ) (s : ℝ) :
    ∀ᵐ q ∂roll Q a 0 T, impulse ρ (tagged W s τ (J-I)) q =
      tagged W s τ (charge ρ D J) q - tagged W s τ E q := by
  filter_upwards [g.offset] with q hq
  by_cases ht : q.2.1 ≤ τ q.1
  · simp only [impulse,tagged,onBand,paidUntil,after,ite_eq_left ht,charge,
      ← hq ht,Pi.sub_apply]
    split <;> ring
  simp [impulse,tagged,onBand,paidUntil,ht]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.last_lower
#print axioms StableHeat.Growth.Sampling.Quadratic.last_offset

