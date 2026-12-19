import checks.UnitKernelCost

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

def sourceFloor (a : ℝ) := Form.Z / exp (Form.Z^(a-1) / ((3-a)/2))

lemma sourceFloor_pos (a) : 0 < sourceFloor a :=
  div_pos Form.Z_pos (exp_pos _)

lemma unit_source_floor (ha : a ∈ Ioo (1:ℝ) 2) (x) :
    sourceFloor a * StableHeat.weight x ≤ pointV a 1 1 x := by
  have h := (free_initial Free.kernel).compare_integrable (unit_source_killed ha)
    (kernel_cost ha).1 (fun r hr y => by rw [sub_zero]; exact unit_source_rate ha hr y) one_pos x
  rw [(kernel_cost ha).2,K_scale one_pos,sqrt_one,div_one,div_one] at h
  rw [sourceFloor,div_mul_eq_mul_div,div_le_iff₀' (exp_pos _)]
  exact h

lemma source_comparison (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (x) :
    sourceFloor a * StableHeat.weight x ≤ pointV a 1 1 x ∧
      pointV a 1 1 x ≤ pointV a L 1 x :=
  ⟨unit_source_floor ha x,point_mono ha zero_le_one hL zero_lt_one x⟩

theorem floor_by_kernel (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ b > 0, ∀ ε > 0, ∀ t ≥ ε, ∀ x y,
      t^(-p a)*StableHeat.weight ((y-x)/√t) ≤ b*SPDE.diracTest a (pulse a ε) t x y := by
  have hc := sourceFloor_pos a
  refine ⟨(sourceFloor a)⁻¹,by positivity,fun ε he t ht x y => ?_⟩
  have hp := he.trans_le ht
  have hr : (t/ε)^γ a = pulse a ε * t^γ a := by
    rw [div_rpow hp.le he.le,pulse,rpow_neg he.le,div_eq_mul_inv,mul_comm]
  have hv := source_comparison ha (one_le_rpow ((one_le_div he).mpr ht) (gamma_pos ha).le)
    ((y-x)/√t)
  rw [hr] at hv
  rw [SPDE.diracTest,point_scaling ha (pulse_pos _ he).le hp,le_inv_mul_iff₀ hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv.1.trans hv.2) (by positivity)

end StableHeat.Mix

#print axioms StableHeat.Mix.sourceFloor_pos
#print axioms StableHeat.Mix.unit_source_floor
#print axioms StableHeat.Mix.source_comparison
#print axioms StableHeat.Mix.floor_by_kernel

