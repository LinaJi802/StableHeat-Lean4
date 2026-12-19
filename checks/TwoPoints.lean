import checks.UniformRestart

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}

open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C : ℝ}
local notation "ρ₀" => ρ a (Lambda a)


/-- A single remainder for all initial states of the given mass, all positive
ages up to one, all locations, and even all scores in the density window. -/
theorem two_points (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1)
    (hB : 0 ≤ B) (H : Bounds) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ T ∈ Ioc (0:ℝ) 1, ∀ x S,
        Window H a ε d μ T x S →
        ε^(-ρ₀) * (∫ ω, S ω ∂base a) ≤ C * T^(-ρ₀-k) + R d := by
  obtain ⟨C,hC,hu⟩ := uniform_gap ha hk hB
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

open Classical in
/-- Score after restarting at absolute time b. The time used for the box is
b+T while the canonical process is run for elapsed time T. -/
def afterRestart (U : Rule) (a d : ℝ) (μ : State) (b T x : ℝ) (ω : World) :=
  if (b+T,x) ∈ box then rating U a d μ ω T x else 0

lemma score_window (U a d μ b T x) :
    Window (relax U.H) a (grid U.j) d μ T x (afterRestart U a d μ b T x) := by
  unfold afterRestart
  by_cases h : (b+T,x) ∈ box
  · simp only [ite_eq_left h]
    refine ⟨mrating U a d μ measurable_id' measurable_const measurable_const,
      fun ω => rating_range ..,?_⟩
    filter_upwards [wipe_ae a T] with ω hw hp
    unfold rating at hp
    rw [hw] at hp
    exact (grade_pos hp).1.1
  · simp only [ite_eq_right h]
    exact ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩,
      ae_of_all _ fun _ hp => (lt_irrefl _ hp).elim⟩

/-- Equation (3.19), for the actual tapered score and grid of the selection
argument. The constants can be taken simultaneously for every rule with
the same bounds, independently of the restart time, even outside [1,2). -/
theorem restart_score (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1)
    (hB : 0 ≤ B) (H : Bounds) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ b, ∀ T ∈ Ioc (0:ℝ) 1, ∀ x,
      ∀ U : Rule, U.H = H → grid U.j = ε →
        ε^(-ρ₀) * (∫ ω, afterRestart U a d μ b T x ω ∂base a) ≤
          C * T^(-ρ₀-k) + R d := by
  obtain ⟨C,hC,h⟩ := two_points ha hk hB (relax H)
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨R,hR,hr⟩ := h ε he
  refine ⟨R,hR,?_⟩
  intro d hd μ hm b T hT x U hU hj
  apply hr d hd μ hm T hT x
  rw [← hU,← hj]
  exact score_window ..

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.two_points
#print axioms StableHeat.Cut.Laplace.restart_score

