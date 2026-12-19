import checks.PairNorm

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

variable {U V : Ω → ℝ} {Lₙ : ℕ → Ω → ℝ} {Jₙ : ℕ → Fee Ω} {Λ : Measure (Ω × Mark)}

structure JumpLimit (Λ : Measure (Ω × Mark)) (ρ : Ω × Mark → ℝ≥0∞)
    (Jₙ : ℕ → Fee Ω) (J : Fee Ω) : Prop where
  energy : Integrable (bracket ρ J) Λ
  bound : ∃ H, Integrable H Λ ∧ ∀ n, ∀ᵐ q ∂Λ, bracket ρ (Jₙ n) q ≤ H q
  limit : ∀ᵐ q ∂Λ, (ρ q).toReal = 0 ∨ Tendsto (fun n => Jₙ n q) atTop (𝓝 (J q))

omit m in
lemma residual_square (ρ : Ω × Mark → ℝ≥0∞) (J I : Fee Ω) (q) :
    ‖bracket ρ (J-I) q‖ ≤ 2*(bracket ρ J q + bracket ρ I q) := by
  have h : (J q - I q)^2 ≤ 2*((J q)^2 + (I q)^2) := by nlinarith [sq_nonneg (J q + I q)]
  simp only [bracket,impulse,Pi.sub_apply,Real.norm_of_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left h (ENNReal.toReal_nonneg (a := ρ q))).trans_eq (by ring)

lemma JumpLimit.distance (h : JumpLimit Λ ρ Jₙ J) (hi : Integrable (bracket ρ I) Λ)
    (hh : ∀ n, Integrable (bracket ρ (Jₙ n - I)) Λ) :
    Integrable (bracket ρ (J-I)) Λ ∧
    Tendsto (fun n => ∫ q, bracket ρ (Jₙ n - I) q ∂Λ) atTop
      (𝓝 (∫ q, bracket ρ (J-I) q ∂Λ)) := by
  obtain ⟨H,hH,hb⟩ := h.bound
  have hu (n) : ∀ᵐ q ∂Λ, ‖bracket ρ (Jₙ n - I) q‖ ≤ 2*(H q + bracket ρ I q) := by
    filter_upwards [hb n] with q hq
    exact (residual_square _ _ _ _).trans (by gcongr)
  have hv : ∀ᵐ q ∂Λ, Tendsto (fun n => bracket ρ (Jₙ n - I) q) atTop
      (𝓝 (bracket ρ (J-I) q)) := by
    filter_upwards [h.limit] with q hq
    rcases hq with hq|hq
    · simp [bracket,impulse,hq]
    exact ((hq.sub (tendsto_const_nhds (x := I q))).pow 2).const_mul (ρ q).toReal
  have hk := (hH.add hi).const_mul 2
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hh n).aemeasurable) hv
  refine ⟨((h.energy.add hi).const_mul 2).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun _ => residual_square _ _ _ _),?_⟩
  exact tendsto_integral_of_dominated_convergence _ (fun n => (hh n).aestronglyMeasurable) hk hu hv

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.residual_square
#print axioms StableHeat.Growth.Sampling.Quadratic.JumpLimit.distance

