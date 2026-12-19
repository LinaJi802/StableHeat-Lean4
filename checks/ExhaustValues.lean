import checks.SequenceTrace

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


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

def uniformOn (Q : Measure Ω) (T B : ℝ) (V : ℕ → Track Ω) :=
  ∀ n, ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, |V n r w| ≤ B

lemma value_converges [IsFiniteMeasure Q] (hv : ∀ n, Trace Q ℱ T (V n) (V₀ n))
    (hh : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w)
    (hb : uniformOn Q T B V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hw : Weight ℱ Q s W) :
    Tendsto (fun n => value Q s t W (V n)) atTop (𝓝 (value Q s t W X)) := by
  have h₁ : s ∈ Icc (0:ℝ) T := ⟨hs,hst.trans ht⟩
  have h₂ : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst,ht⟩
  refine tendsto_integral_of_dominated_convergence (fun w => ‖W w‖ * (B+B))
    (fun n => (hw.prod_int (move_int (hv n) hs hst ht)).aestronglyMeasurable)
    (hw.int.norm.mul_const _) ?_ ?_
  · intro n
    filter_upwards [hb n] with w h
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    simp only [Real.norm_eq_abs]
    exact add_le_add (h _ h₂) (h _ h₁)
  filter_upwards [hh] with w he
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  simp only [move,hn _ h₁,hn _ h₂]

lemma bill_converges (hw : Weight ℱ Q s W) (hi : Integrable D (roll Q a s t))
    (hm : ∀ n, Integrable (fees n) (roll Q a s t))
    (hh : ∀ᵐ q ∂roll Q a s t, ∀ᶠ n in atTop, fees n q = D q)
    (hb : ∀ n, ∀ᵐ q ∂roll Q a s t, fees n q = 0 ∨ fees n q = D q) :
    Tendsto (fun n => bill Q a s t W (fees n)) atTop (𝓝 (bill Q a s t W D)) := by
  refine tendsto_integral_of_dominated_convergence (fun q => ‖W q.1 * D q‖)
    (fun n => (hw.lift (hm n)).aestronglyMeasurable) (hw.lift hi).norm ?_ ?_
  · intro n
    filter_upwards [hb n] with q hq
    rcases hq with h|h <;> simp [h]
    positivity
  filter_upwards [hh] with q he
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  rw [hn]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.value_converges
#print axioms StableHeat.Growth.Sampling.Quadratic.bill_converges

