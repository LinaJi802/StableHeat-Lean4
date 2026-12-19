import checks.GaussianDeficit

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



def criterion (a k η : ℝ) := k ∈ Ioo (0:ℝ) (1/2) ∧ p₀ a * (1-2*k) < η

lemma exponent_choice (ha : a ∈ Ioo (1:ℝ) 2) (hη : η ∈ Ioc (0:ℝ) 1) :
    ∃ k, criterion a k η := by
  have hp := one_lt_p ha
  have hp' := zero_lt_one.trans hp
  have he : 0 < η / p₀ a := div_pos hη.1 hp'
  have hh : η / p₀ a ≤ 1 := (div_le_one hp').mpr (hη.2.trans hp.le)
  refine ⟨(1-η/p₀ a/2)/2,⟨by linarith,by linarith⟩,?_⟩
  have hm : p₀ a * (1-2*((1-η/p₀ a/2)/2)) = η/2 := by field_simp; ring
  rw [hm]
  linarith [hη.1]

theorem deficit_holder (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ μ : State, ∀ ε > 0, ∀ t ≥ ε, ∀ x,
      pointGap μ a (pulse a ε) t x ≤ C*(ε/t)^ρ₀ * spread μ a t x k ∧
      C*(ε/t)^ρ₀ * spread μ a t x k ≤ C*(ε/t)^ρ₀ *
        (statistic μ a t x ^ (2*k) * (t^(-p₀ a) * mass μ) ^ (1-2*k)) := by
  obtain ⟨C,hC,h⟩ := gaussian_deficit ha hk
  refine ⟨C,hC,fun μ ε he t ht x => ?_⟩
  have hl := pulse_pos a he
  have ht' := he.trans_le ht
  refine ⟨?_,mul_le_mul_of_nonneg_left (holder_statistic μ a x ht' hk) (by positivity)⟩
  rw [pointGap,spread,← eval_scale,← eval_scale,eval,eval,eval]
  have hr := (dirac_data ha (mul_nonneg two_pos.le hl.le) ht' x).integrable (μ := μ)
  have hs := (dirac_data ha hl.le ht' x).integrable (μ := μ)
  rw [← integral_sub hr hs]
  exact integral_mono (hr.sub hs) (((gaussianAt_bb t x hk.1.le).integrable.const_mul _).const_mul _)
    (h ε he t ht' x)

end StableHeat.Selection

#print axioms StableHeat.Selection.exponent_choice
#print axioms StableHeat.Selection.deficit_holder

