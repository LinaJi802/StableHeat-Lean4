import checks.UniformByHolder

noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}



open Function (uncurry)
variable {F G : ℝ → ℝ → ℝ}

def spatialPrice (B t : ℝ) := ∫ y in Icc (-1:ℝ) 1, (max (√t) |y|)^(-B)

lemma centered_kernel (B) (ht : 0 < t) :
    (fun y => (max (√t) |y|)^(-B)) = kernel B t 0 := by
  ext y
  simp [kernel,distance,abs_of_pos ht]

lemma spatial_bounds (hB : 1 < B) (ht : t ∈ Ioc (0:ℝ) 1) :
    2 ≤ spatialPrice B t ∧ spatialPrice B t ≤ unit B*t^slope B := by
  have hu := kernel_budget hB ht.1 0
  have hi : IntegrableOn (fun y => (max (√t) |y|)^(-B)) (Icc (-1:ℝ) 1) := by
    rw [centered_kernel B ht.1]; exact hu.int.integrableOn
  constructor
  · have h : (∫ _y in Icc (-1:ℝ) 1, (1:ℝ)) = 2 := by
      rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,volume_Icc]
      norm_num
    refine h.symm.le.trans (integral_mono_ae (integrable_const _) hi ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact one_le_rpow_of_pos_of_le_one_of_nonpos
      ((sqrt_pos_of_pos ht.1).trans_le (le_max_left _ _))
      (max_le (sqrt_le_one.mpr ht.2) (abs_le.mpr hy))
      (neg_nonpos.mpr (zero_le_one.trans hB.le))
  rw [spatialPrice,centered_kernel B ht.1]
  exact (setIntegral_le_integral hu.int hu.nn).trans hu.le

lemma displaced_site (hB : 1 < B) (ht : 0 < t) (hx : |x| ≤ 1/4) :
    Budget (volume.restrict site) (kernel B t x) (spatialPrice B t) := by
  let f := (Icc (-1:ℝ) 1).indicator (kernel B t 0)
  have hi : Integrable f := (kernel_budget hB ht 0).int.indicator measurableSet_Icc
  have hs := site_budget hB ht x
  refine ⟨hs.nn,hs.int,?_⟩
  rw [spatialPrice,centered_kernel B ht,← integral_indicator measurableSet_Icc,
    ← integral_sub_right_eq_self f x,← integral_indicator msite]
  refine integral_mono (integrable_indicator_iff msite |>.mpr hs.int) (hi.comp_sub_right x)
    fun y => ?_
  by_cases hy : y ∈ site
  · have he : y-x ∈ Icc (-1:ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    unfold f
    rw [indicator_of_mem hy,indicator_of_mem he,kernel,kernel,sub_zero]
  rw [indicator_of_notMem hy]
  exact indicator_nonneg (fun _ _ => kernel_nn ..) _

end StableHeat.Selection

#print axioms StableHeat.Selection.spatial_bounds
#print axioms StableHeat.Selection.displaced_site

