import checks.RestartGap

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


theorem uniform_gap (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ d > 0, ∀ μ, mass μ ≤ B → ∀ T ∈ Ioc (0:ℝ) 1, ∀ x,
      flat a d μ (pulse a ε) T x ≤ C * (ε^ρ₀ * T^(-ρ₀-k)) + residual a ε d := by
  obtain ⟨C,hC,h⟩ := uniform_laplace ha hk hB
  refine ⟨max C 1,hC.trans_le (le_max_left _ _),?_⟩
  intro ε he d hd μ hm T hT x
  have hl := pulse_pos a he.1
  have hv := hT.1
  rcases le_total ε T with hu | hu
  · apply (flat_gap ha hd μ hT hl.le x).trans
    exact add_le_add_left ((h μ hm ε he.1 T hu x).trans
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

/-- All that is required from the screen for the two-point estimate. -/
def Window (H : Bounds) (a ε d : ℝ) (μ : State) (T x : ℝ) (S : World → ℝ) : Prop :=
  Measurable S ∧ (∀ ω, S ω ∈ Icc (0:ℝ) 1) ∧
    ∀ᵐ ω ∂base a, 0 < S ω → pulse a ε * density a d μ T ω x ∈ Icc H.c₁ H.c₂

lemma window_bound {H : Bounds} {S : World → ℝ} (he : 0 < ε)
    (h : Window H a ε d μ T x S) :
    floorValue H * (∫ ω, S ω ∂base a) ≤ flat a d μ (pulse a ε) T x := by
  have hi : Integrable S (base a) := .of_bound h.1.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [norm_eq_abs,abs_of_nonneg (h.2.1 ω).1];exact (h.2.1 ω).2)
  have hl := (pulse_pos a he).le
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul (floorValue H)) (flat_int a d μ T x hl)
  filter_upwards [h.2.2] with ω hw
  rcases (h.2.1 ω).1.eq_or_lt with e|hp
  · rw [← e,mul_zero]
    exact flicker_nn (mul_nonneg hl (density_nn ..))
  exact (mul_le_of_le_one_right (floorValue_pos H).le (h.2.1 ω).2).trans (flicker_lower (hw hp))

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.uniform_gap
#print axioms StableHeat.Cut.Laplace.window_bound

