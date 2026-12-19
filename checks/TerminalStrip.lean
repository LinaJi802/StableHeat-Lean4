import checks.TotalFromDerivative
import StableHeat.Rectangles.Score

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h c R τ ε : ℝ}

theorem Model.terminal_strip (M : Model a) (hμ : μ ≠ 0) (hτ : 0 < τ) (D : ℝ) :
    ∃ c > 0, ∀ {ε t x}, 0 < ε → ε ≤ t → τ ≤ t → |x| ≤ D →
      c ≤ terminal μ a ε t x zero := by
  obtain ⟨R,hR,h⟩ := mass_compact hμ
  let A := (R+D)/√τ
  obtain ⟨c,hc,_,_,hb⟩ := M.endpoints_by_projection A
  refine ⟨(μ : Measure ℝ).real (Icc (-R) R) * (exp (-(A^2)/2)*c),by positivity,?_⟩
  intro ε t x he ht hs hx
  have hp := he.trans_le ht
  rw [terminal_integral hp]
  refine obs_floor μ x (term_data M.ha he hp data_zero) fun y hy => ?_
  have hz : |(y-x)/√t| ≤ A := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos hτ)
      (sqrt_le_sqrt hs)).trans (div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (abs_le.mpr hy) hx)) (sqrt_nonneg _))
  rw [terminal_identity hp]
  exact mul_le_mul (exp_le_exp.mpr (by
    have hh := sq_le_sq.mpr (hz.trans (le_abs_self _))
    linarith)) (hb ε he t ht _ hz).1 hc.le (exp_pos _).le

theorem Model.terminal_ceiling (M : Model a) (he : 0 < ε) (ht : ε ≤ t)
    (hg : Data g) (μ x) : terminal μ a ε t x g ∈ Icc 0 (Gap.normCeiling M * mass μ) := by
  have hp := he.trans_le ht
  have hd := term_data M.ha he hp hg
  rw [terminal_integral hp]
  refine ⟨obs_nn _ _ hd,obs_sup μ x hd fun y => ?_⟩
  rw [terminal_identity hp]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
    (Gap.w_ceiling M he ht hg _)

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.terminal_strip
#print axioms StableHeat.Mix.Model.terminal_ceiling

