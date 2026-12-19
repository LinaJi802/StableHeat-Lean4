import checks.FiniteGap

noncomputable section
namespace StableHeat.Cut.Laplace
open Set Filter Topology Real MeasureTheory ProbabilityTheory SPDE Cloud Heat Levy
open scoped ENNReal NNReal

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C η D : ℝ}
local notation "ρ₀" => ρ a (Lambda a)

theorem uniform_by_holder (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ T ∈ Ioc (0:ℝ) 1, ∀ x,
      flat a d μ (pulse a ε) T x ≤ C * (ε^ρ₀ * T^(-ρ₀-k)) + residual a ε d := by
  obtain ⟨C,hC,h⟩ := holder_transform ha hk hB
  refine ⟨max C 1,hC.trans_le (le_max_left _ _),?_⟩
  intro ε he d hd μ hm T hT x
  have hl := pulse_pos a he.1
  have hv := hT.1
  rcases le_total ε T with hu | hu
  · apply (finite_gap ha hd μ hT hl.le x).trans
    exact add_le_add_left ((h μ hm ε he.1 T ⟨hu,hT.2⟩ x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
        (rpow_pos_of_pos he.1 _).le (rpow_pos_of_pos hv _).le))) _
  have hp : 0 ≤ residual a ε d :=
    mul_nonneg (mixed_pos ha hd).le (mul_nonneg (by positivity) Form.Z_pos.le)
  refine (flat_mem a d μ hl.le T x).2.trans
    ((one_le_mul_of_one_le_of_one_le (le_max_right _ _) ?_).trans (le_add_of_nonneg_right hp))
  rw [sub_eq_add_neg (-ρ₀),rpow_add hv,rpow_neg hv.le ρ₀,← mul_assoc,← div_eq_mul_inv]
  exact one_le_mul_of_one_le_of_one_le
    ((one_le_div (rpow_pos_of_pos hv _)).mpr (rpow_le_rpow hv.le hu (rates ha).1.le))
    (one_le_rpow_of_pos_of_le_one_of_nonpos hv hT.2 (neg_nonpos.mpr hk.1.le))

theorem two_points_by_holder (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1)
    (hB : 0 ≤ B) (H : Bounds) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ T ∈ Ioc (0:ℝ) 1, ∀ x S,
        Window H a ε d μ T x S →
        ε^(-ρ₀) * (∫ ω, S ω ∂base a) ≤ C * T^(-ρ₀-k) + R d := by
  obtain ⟨C,hC,hu⟩ := uniform_by_holder ha hk hB
  have hp := floorValue_pos H
  refine ⟨C / floorValue H,div_pos hC hp,?_⟩
  intro ε he
  have hv := rpow_pos_of_pos he.1 ρ₀
  let D := floorValue H * ε^ρ₀
  have hD : 0 < D := mul_pos hp hv
  refine ⟨fun d => residual a ε d / D,?_,?_⟩
  · simpa using (residual_limit ha ε).div_const D
  intro d hd μ hm T hT x S hS
  have h := (window_bound he.1 hS).trans (hu ε he d hd μ hm T hT x)
  rw [rpow_neg he.1.le]
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = floorValue H * (∫ ω, S ω ∂base a) := by
      unfold D
      field_simp
    _ ≤ C * (ε^ρ₀ * T^(-ρ₀-k)) + residual a ε d := h
    _ = _ := by
      rw [mul_add,mul_div_cancel₀ _ hD.ne']
      unfold D
      field_simp


open Selection.Randomized

theorem restart_by_holder (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1)
    (hB : 0 ≤ B) (H : Bounds) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ b, ∀ T ∈ Ioc (0:ℝ) 1, ∀ x,
      ∀ U : Rule, U.H = H → grid U.j = ε →
        ε^(-ρ₀) * (∫ ω, afterRestart U a d μ b T x ω ∂base a) ≤
          C * T^(-ρ₀-k) + R d := by
  obtain ⟨C,hC,h⟩ := two_points_by_holder ha hk hB (relax H)
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨R,hR,hr⟩ := h ε he
  refine ⟨R,hR,?_⟩
  intro d hd μ hm b T hT x U hU hj
  apply hr d hd μ hm T hT x
  rw [← hU,← hj]
  exact score_window ..

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.uniform_by_holder
#print axioms StableHeat.Cut.Laplace.two_points_by_holder
#print axioms StableHeat.Cut.Laplace.restart_by_holder

