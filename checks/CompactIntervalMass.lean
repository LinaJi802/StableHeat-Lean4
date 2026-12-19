import checks.LaplaceGap

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

def central (R : ℝ) := Icc (-√(2*R)) √(2*R)

lemma central_iff (hR : 0 ≤ R) {y : ℝ} : y ∈ central R ↔ y^2 ≤ 2*R := by
  rw [central,mem_Icc,← abs_le,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]

lemma half_mass (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hz : mass μ-mass η = z)
    (hm : second μ η z R) :
    z/2 ≤ ∫ y, (central R).indicator (fun _ => (1:ℝ)) y
      ∂((μ : Measure ℝ) - (η : Measure ℝ)) := by
  let q := (μ : Measure ℝ) - (η : Measure ℝ)
  have hn : 0 ≤ z := hz ▸ sub_nonneg.mpr (mass_le ho)
  have he : (∫ _ : ℝ, (1:ℝ) ∂q) = z := by
    rw [← difference_integral ho (BB.const (1:ℝ)),difference,eval_one,eval_one,hz]
  by_cases hR : 0 < R
  · have hi : Integrable ((central R).indicator (fun _ => (1:ℝ))) q :=
      (integrable_const _).indicator measurableSet_Icc
    have hx (y : ℝ) : 2*R * 1 - y^2 ≤ (2*R) * (central R).indicator (fun _ => (1:ℝ)) y := by
      by_cases hy : y ∈ central R
      · rw [indicator_of_mem hy]; linarith [sq_nonneg y]
      rw [indicator_of_notMem hy]
      linarith [not_le.mp (mt (central_iff hR.le).mpr hy)]
    have hl := integral_mono (((integrable_const (μ := q) (1:ℝ)).const_mul (2*R)).sub hm.1)
      (hi.const_mul (2*R)) hx
    rw [integral_sub' ((integrable_const (μ := q) (1:ℝ)).const_mul (2*R)) hm.1,
      integral_const_mul,integral_const_mul,he] at hl
    refine le_of_mul_le_mul_left ?_ (show 0 < 2*R by positivity)
    linarith only [hl,hm.2]
  have h₀ := (hm.2.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hR) hn)).antisymm
    (integral_nonneg fun y => sq_nonneg y)
  refine (half_le_self hn).trans_eq (he.symm.trans (integral_congr_ae ?_))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg y) hm.1).mp h₀] with y hy
  have he' : y = 0 := sq_eq_zero_iff.mp hy
  subst y
  exact (indicator_of_mem (show (0:ℝ) ∈ central R from
    ⟨neg_nonpos.mpr (sqrt_nonneg _),sqrt_nonneg _⟩) (fun _ => (1:ℝ))).symm

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.central_iff
#print axioms StableHeat.Growth.Laplace.half_mass

