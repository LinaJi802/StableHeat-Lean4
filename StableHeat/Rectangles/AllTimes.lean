import StableHeat.SPDE.Density

/-! A mesh-independent density point. Monotonicity of √t times the
heat kernel sandwiches every positive time between adjacent mesh values. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real MeasureTheory Filter Topology Heat
variable {s t x y : ℝ} {μ : State}

lemma scaled_smoothing (hs : 0 < s) (ht : s ≤ t) (x) (μ : State) :
    √s * M s x μ ≤ √t * M t x μ := by
  have ht' := hs.trans_le ht
  rw [M,M,eval,eval,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((K_bb hs x).integrable.const_mul _)
    ((K_bb ht' x).integrable.const_mul _) (fun y => ?_)
  have he (r) (hr : 0 < r) : √r*K r (y-x) = Form.Z*exp (-((y-x)^2)/(2*r)) := by
    rw [K,← mul_assoc,mul_div_cancel₀ _ (sqrt_pos_of_pos hr).ne']
  rw [heatTest,heatTest,he _ hs,he _ ht']
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) Form.Z_pos.le
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

def bracket (t : ℝ) : ℕ := ⌊t⁻¹-1⌋₊

lemma bracket_top : Tendsto bracket (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop ((n:ℝ)+1))] with r hr
  exact Nat.le_floor (by linarith)

lemma bracket_bound (ht : 0 < t) (hl : t ≤ 1) :
    mesh (bracket t+1) ≤ t ∧ t ≤ mesh (bracket t) := by
  have ha := (one_le_inv₀ ht).mpr hl
  have h₁ := Nat.floor_le (sub_nonneg.mpr ha)
  have h₂ := Nat.lt_floor_add_one (t⁻¹-1)
  rw [mesh,mesh,Nat.cast_add,Nat.cast_one,one_div,one_div]
  constructor
  · rw [← inv_le_inv₀ ht (by positivity),inv_inv]
    unfold bracket
    linarith
  · rw [← inv_le_inv₀ (by positivity) ht,inv_inv]
    unfold bracket
    linarith

def meshRatio (n : ℕ) := √(mesh n) / √(mesh (n+1))

lemma ratio_limit : Tendsto meshRatio atTop (𝓝 1) := by
  have he : meshRatio = fun n => √(1+mesh n) := by
    ext n
    rw [meshRatio,← sqrt_div (mesh_pos n).le]
    congr 1
    unfold mesh
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he]
  simpa using ((tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_add 1).sqrt

lemma smoothing_limits {n : ℕ} (ht : 0 < t) (hl : mesh (n+1) ≤ t) (hu : t ≤ mesh n)
    (x) (μ : State) :
    M (mesh (n+1)) x μ/meshRatio n ≤ M t x μ ∧ M t x μ ≤ meshRatio n*M (mesh n) x μ := by
  have hm := mesh_pos n
  have hp := mesh_pos (n+1)
  have h₀ := M_nn ht x μ
  constructor
  · rw [meshRatio,div_div_eq_mul_div,div_le_iff₀ (by positivity),mul_comm,mul_comm (M t x μ)]
    exact (scaled_smoothing hp hl x μ).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hu) h₀)
  · rw [meshRatio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hl) h₀).trans (scaled_smoothing ht hu x μ)

lemma all_times (h : Tendsto (fun n => M (mesh n) x μ) atTop (𝓝 y)) :
    Tendsto (fun t => M t x μ) (𝓝[>] 0) (𝓝 y) := by
  have he : ∀ᶠ t in 𝓝[>] 0,
      M (mesh (bracket t+1)) x μ/meshRatio (bracket t) ≤ M t x μ ∧
      M t x μ ≤ meshRatio (bracket t)*M (mesh (bracket t)) x μ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht hl
    exact smoothing_limits ht (bracket_bound ht (le_of_lt hl)).1 (bracket_bound ht (le_of_lt hl)).2 x μ
  have hu := (ratio_limit.mul h).comp bracket_top
  have hl := (((h.comp (tendsto_add_atTop_nat 1)).div ratio_limit one_ne_zero)).comp bracket_top
  rw [one_mul] at hu
  rw [div_one] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

end StableHeat.SPDE
