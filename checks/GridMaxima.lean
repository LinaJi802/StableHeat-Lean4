import checks.PositiveTransform

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}
variable {J : ℕ} {η : ℝ}

theorem variance_prefix (D : ℕ → Ω → ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hd : ∀ j < J, Integrable (fun ω => D j ω ^ 2) P ∧
      (∫ ω, D j ω ^ 2 ∂P) ≤ C^2)
    (hs : ∀ n ≤ J, Integrable (fun ω => partialSum D n ω ^ 2) P ∧
      (∫ ω, partialSum D n ω ^ 2 ∂P) ≤ C^2 * n) :
    1 - η ≤ P.real {ω | ∀ l ≤ J, ∀ i < l,
      |partialSum D l ω - partialSum D i ω| ≤ δ*l + prefixAllowance C δ η} := by
  obtain ⟨A,_,ha,ht⟩ := Manuscript.lemma33_by_maxima C δ hδ η hη
  have h (n : ℕ) : Manuscript.sumThrough (fun j => D (j-1)) n = partialSum D n := by
    ext w; simp [partialSum,Manuscript.sumThrough]
  have hh := ht P (fun j => D (j-1)) J
  simp only [h,ha] at hh
  refine hh (fun j hj => ?_) (fun n hn => ?_)
  · have hb := hd (j-1) (by have := hj.1; have := hj.2; omega)
    exact ⟨hb.1,(sqrt_le_iff.mpr ⟨hC,hb.2⟩)⟩
  · have hb := hs n hn.2
    exact ⟨hb.1,sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity)]; exact hb.2⟩⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.variance_prefix

