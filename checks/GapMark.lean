import checks.BandFloor


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def comparison (a : ℝ) := (unitPrice a * slabCost 2)⁻¹

lemma pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < comparison a :=
  inv_pos.mpr (mul_pos (unitPrice_pos ha) (slabCost_pos _))

lemma reverse (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hu : D ≤ 1)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hi : v ≤ x/D) :
    (x/D)^a ≤ comparison a * costRate a D v x := by
  rw [comparison,le_inv_mul_iff₀ (mul_pos (unitPrice_pos ha) (slabCost_pos 2))]
  refine slab_integral ha hD hv hx fun z hz hl hr => ?_
  exact slab_lower hD ((mul_le_mul_of_nonneg_right hi hz).trans hr) hx hz
    (boost_floor hD hu hl) hr

/-- The restriction of the reverse estimate to the slab used in (4.6). -/
lemma reverse_one (ha : a ∈ Ioo (1:ℝ) 2) (hD : 0 < D) (hu : D ≤ 1)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hi : 2*v ≤ x/D) :
    (x/D)^a ≤ comparison a * costRate a D v x := by
  rw [comparison,le_inv_mul_iff₀ (mul_pos (unitPrice_pos ha) (slabCost_pos 2))]
  refine slab_integral ha hD hv hx fun z hz hl hr => ?_
  have hs := slab_condition hD hu hi hz hl hr
  rw [paper_floor] at hs
  exact slab_lower hD (hs.1.trans (by norm_num)) hx hz hs.2 hr

lemma tangentFactor (ha : a ∈ Ioo (1:ℝ) 2) : (2:ℝ)^(a-1) ≤ a := by
  have h := rpow_one_add_le_one_add_mul_self (s := (1:ℝ)) (by norm_num)
    (sub_nonneg.mpr ha.1.le) (by linarith [ha.2] : a-1≤1)
  rw [one_add_one_eq_two,mul_one,add_sub_cancel] at h
  exact h

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.reverse
#print axioms StableHeat.Growth.Sampling.reverse_one
#print axioms StableHeat.Growth.Sampling.tangentFactor

