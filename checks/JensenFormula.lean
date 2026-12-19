import StableHeat.Weight.Deficit

noncomputable section
namespace StableHeat.Physical
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def firstGap (T h : ℝ) (u v : Density Ω) (z : ℝ × Ω) :=
  ∫ x, omega T (z.1+h) x * gap q h x (u z.1 z.2) (v z.1 z.2)

def secondGap (T h : ℝ) (u v : Density Ω) (z : ℝ × Ω) :=
  ∫ x, omega T (z.1+h) x * ∫ y, excess q h x (u z.1 z.2) (v z.1 z.2) y

/-- Restore Lebesgue measure in space and retain both integrability statements. -/
theorem jensen_on_slices (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    ∀ᵐ z ∂band P τ T,
      raw q T u v z - layer q T h u v z = firstGap q T h u v z ∧
      firstGap q T h u v z = secondGap q T h u v z ∧
      Integrable (fun x => omega T (z.1+h) x * gap q h x (u z.1 z.2) (v z.1 z.2)) ∧
      (∀ x, Integrable (excess q h x (u z.1 z.2) (v z.1 z.2))) ∧
      0 ≤ secondGap q T h u v z := by
  filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg hs
  obtain ⟨hi,he⟩ := fall_eq q hh.1 (add_le_add hs.2 hh.2) hf.slice hg.slice
  rw [weighted] at he
  have hj := jensen q hh.1 hf.slice hg.slice
  have hr : firstGap q T h u v z = secondGap q T h u v z := by
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (omega T (z.1+h) x * ·) (hj x).2.symm)
  refine ⟨he.symm,hr,(weight_int _ _ _).mp hi,fun x => (hj x).1,?_⟩
  rw [← hr]
  exact integral_nonneg (fun x => mul_nonneg (omega_pos _ _ _).le
    (gap_nn q hh.1 hf.slice hg.slice x))

/-- Both equalities in (2.37) in the order of integration used in the text. -/
theorem jensen_formula (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    let A := ∫ w, (∫ s in Ioc τ T, firstGap q T h u v (s,w)) ∂P
    let B := ∫ w, (∫ s in Ioc τ T, secondGap q T h u v (s,w)) ∂P
    Integrable (firstGap q T h u v) (band P τ T) ∧
    Integrable (secondGap q T h u v) (band P τ T) ∧
    deficit q τ T P X Y u v h = A ∧ A = B ∧ 0 ≤ B := by
  have hj := jensen_on_slices q hx hy hτ hh T
  have h₁ := hj.mono fun _ h => h.1
  have h₂ := hj.mono fun _ h => h.2.1
  have hi := ((raw_int q hx hy hτ T).sub (layer_int q hx hy hτ hh T)).congr h₁
  have hk := hi.congr h₂
  refine ⟨hi,hk,?_,?_,?_⟩
  · rw [deficit_eq q hx hy hτ hh T,integral_congr_ae h₁,integral_prod_symm _ hi]
  · exact (integral_prod_symm _ hi).symm.trans ((integral_congr_ae h₂).trans
      (integral_prod_symm _ hk))
  · exact (integral_nonneg_of_ae (hj.mono fun _ h => h.2.2.2.2)).trans_eq (integral_prod_symm _ hk)

end StableHeat.Physical

#print axioms StableHeat.Physical.jensen_on_slices
#print axioms StableHeat.Physical.jensen_formula

