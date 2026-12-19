import checks.OriginalMarks

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace

variable (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
  (he : 0 < Laplace.start μ η a z h t x)
include q ht hh he
local notation "V₁" => cone a (t+h) x
local notation "X₁" => Laplace.G X Y a 1 h t x
local notation "X₀" => priorG X Y a 1 h t x
local notation "Y₁" => currentExp Y V₁
local notation "Y₀" => previousExp Y V₁
local notation "J₁" => gapJump a X Y ξ ξ' 1 h t x
local notation "K₁" => expJump a Y V₁ ξ'
local notation "E₁" => earlyB X Y ξ ξ' a h t x
local notation "R₁" => earlyChange X Y ξ ξ' a 1 h t x
local notation "P₁" => fiber P X Y μ η a z h t x

lemma fiber_bound :
    ∀ᵐ w ∂P₁, ∃ δ > 0, ∀ s ∈ Icc 0 t, δ ≤ X₁ s w ∧ X₁ s w ≤ Y₁ s w ∧ Y₁ s w ≤ 1 := by
  have := fiber_prob q ht hh he
  filter_upwards [(backed q ht hh he).uniform_positive] with w hw
  obtain ⟨δ,hd,hb⟩ := hw
  refine ⟨δ*z,mul_pos hd q.positive,fun s hs => ?_⟩
  have hv := hb s (Icc_subset_Icc_right ht.2 hs)
  rw [stopG,min_eq_left hs.2] at hv
  refine ⟨?_,?_,transform_le (cone_transit H.ha hh t x |>.data hs) _⟩
  · refine (mul_le_mul_of_nonneg_right hv q.positive.le).trans_eq ?_
    rw [G,G,Laplace.score,Laplace.score,div_one,div_mul_cancel₀ _ q.positive.ne']
  rw [G,Laplace.score,div_one]
  exact sub_le_self _ (exp_pos _).le

theorem fiber_model :
    GapModel P₁ N t R₁ X₁ X₀ Y₁ Y₀ J₁ K₁ E₁ := by
  have C₀ := fiber_balance q ht hh he
  have hx := fiber_process q ht hh he (gap_process H ht hh 1 x) (MarkReal.const ℱ 0)
  have hy := fiber_low q ht hh he
  have hm := earlyB_meas H h t x
  have hu := original_marks (x := x) H ht hh
  exact ⟨C₀,fun _ => ENNReal.ofReal_ne_top,hx,hy,hm,fiber_bound q ht hh he,
    C₀.ac.ae_le hu,C₀.ac.ae_le (original_off H ht.2),
    updates_roll N ht.1 C₀.ac hx.trace.past hy.trace.past hx.points.mark hy.points.mark
      hm C₀.meas hu⟩

theorem finite_fiber_correction (s : ℝ) :
    ∀ᵐ w ∂P₁, FiniteTotal N (corrJump s E₁) t w :=
  (fiber_model q ht hh he).correction_finite s

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_model
#print axioms StableHeat.Growth.Sampling.Quadratic.finite_fiber_correction

