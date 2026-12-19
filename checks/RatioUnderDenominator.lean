import checks.TimeChangedMartingale
import checks.MartingaleHistory
import checks.ShiftCriterion
import checks.GapOptional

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

variable {Q' : Measure Ω}
lemma ratio_integral_event [IsFiniteMeasure Q]
    (ly : PastLaw Q Q' ℱ T (high Y)) (hy : Trace Q ℱ T Y Y₀)
    (hx : Trace Q ℱ T X X₀) (hs : s ∈ Icc (0:ℝ) T) (hp : ∀ w, 0 < Y s w)
    (ha : MeasurableSet[ℱ s] A) :
    IntegrableOn (X s / Y s) A Q' ∧
      (∫ w in A, (X s / Y s) w ∂Q') = ∫ w in A, X s w ∂Q := by
  have hA := ℱ.le _ _ ha
  let g := A.indicator (X s / Y s)
  have hm : Measurable[ℱ s] g := ((hx.read s hs).div (hy.read s hs)).indicator ha
  have he : (fun w => Y s w * g w) = A.indicator (X s) := by
    funext w
    by_cases hw : w ∈ A <;> simp [g,hw]
    exact mul_div_cancel₀ _ (hp w).ne'
  have hi : Integrable (fun w => Y s w * g w) Q := he.symm ▸
    (hx.weight hs).int.indicator hA
  obtain ⟨hu,hv⟩ := signed_density (R' := Q') (f := Y s) (g := g)
    (fun _ hk => ly.test hs (hk.ennreal_ofReal.comp hm))
    (ae_of_all _ fun w => (hp w).le) (hm.mono (ℱ.le _) le_rfl) hi
  unfold g at hu hv
  rw [integrable_indicator_iff hA] at hu
  rw [he,integral_indicator hA,integral_indicator hA] at hv
  exact ⟨hu,hv⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ratio_integral_event

