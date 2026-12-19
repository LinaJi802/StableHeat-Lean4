import StableHeat.Randomized.Band

/-! The quantile change preserves the full mark law. Integrating the probability of a uniform proposal recovers its intensity. -/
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
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {Z θ v : ℝ} {F : ℝ → ℝ≥0∞}

lemma fullBand_eq (ha : 0 < a) (j) :
    fullBand a j = Ico (radius a j) (2*radius a j) := by
  have h := radius_pos a j
  ext z
  have he : z ∈ fullBand a j ↔ 0 < z ∧ left a < chart a (radius a j) z ∧
      chart a (radius a j) z ≤ 1 := by
    simp only [fullBand,window,mem_union,mem_ofPred_eq,mem_Ioc,half_end]
    have h₀ : left a < mid a := lt_add_of_pos_right _ (half_pos ha)
    have h₁ : mid a < 1 := by linarith [half_end a,half_pos ha]
    unfold mid at *
    grind
  rw [he,mem_Ico]
  have hn := neg_neg_of_pos ha
  change (0 < z ∧ 2^(-a) < (z/radius a j)^(-a) ∧ (z/radius a j)^(-a) ≤ 1) ↔ _
  constructor
  · rintro ⟨hz,hl,hr⟩
    have hp := div_pos hz h
    refine ⟨(one_le_div h).mp ?_,(div_lt_iff₀ h).mp ?_⟩
    · by_contra! hv
      have hh := rpow_lt_rpow_of_neg hp hv hn
      rw [one_rpow] at hh
      exact hh.not_ge hr
    · by_contra! hv
      exact hl.not_ge (rpow_le_rpow_of_nonpos two_pos hv hn.le)
  · rintro ⟨hl,hr⟩
    have hp := h.trans_le hl
    exact ⟨hp,rpow_lt_rpow_of_neg (div_pos hp h) ((div_lt_iff₀ h).mpr hr) hn,
      (rpow_le_rpow_of_nonpos one_pos ((one_le_div h).mpr hl) hn.le).trans_eq (one_rpow _)⟩

lemma band_integral (ha : a ∈ Ioo (1:ℝ) 2) (j) (hm : Measurable F) :
    (∫⁻ z in fullBand a j, F z ∂nu a) = ENNReal.ofReal (factor a (radius a j)) *
      ((∫⁻ v in Ioc 0 (half a), F (up a j v)) +
       (∫⁻ v in Ioc 0 (half a), F (down a j v))) := by
  have ha' := zero_lt_one.trans ha.1
  rw [fullBand,lintegral_union (mwindow ..) (disjoint_left.mpr ?_),
    window_integral ha (radius_pos ..) (left_pos a) _ hm,
    window_integral ha (radius_pos ..) (mid_pos ha') _ hm,mul_add]
  · rfl
  intro z hz hz'
  have hh := hz'.2.1
  unfold mid at hh
  exact hh.not_ge hz.2.2

lemma flip_integral (ha : a ∈ Ioo (1:ℝ) 2) (j) (hm : Measurable F) :
    (∫⁻ z in fullBand a j, F (flip a j z) ∂nu a) = ∫⁻ z in fullBand a j, F z ∂nu a := by
  have ha' := zero_lt_one.trans ha.1
  rw [band_integral ha j (F := fun z => F (flip a j z)) (hm.comp (mflip ..)),
    band_integral ha j hm,add_comm]
  exact congrArg (_ * ·) (congrArg₂ (· + ·)
    (setLIntegral_congr_fun measurableSet_Ioc fun v hv => congrArg F (flip_down ha' hv))
    (setLIntegral_congr_fun measurableSet_Ioc fun v hv => congrArg F (flip_up ha' hv)))



def proposalRate (a : ℝ) (j : ℕ) : ℝ := grid j ^ (1 - Lambda a)
lemma proposalRate_pos (a j) : 0 < proposalRate a j := rpow_pos_of_pos (grid_pos _) _
lemma proposalRate_le (hl : Lambda a < 1) (j) : proposalRate a j ≤ 1 :=
  rpow_le_one (grid_pos _).le (grid_le _) (sub_nonneg.mpr hl.le)

lemma band_mass (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    nu a (fullBand a j) = ENNReal.ofReal (factor a (radius a j)*(half a+half a)) := by
  have hp := (half_pos (zero_lt_one.trans ha.1)).le
  rw [← setLIntegral_one,band_integral ha j measurable_const,setLIntegral_one,
    Real.volume_Ioc,sub_zero,← ENNReal.ofReal_add hp hp,
    ← ENNReal.ofReal_mul (factor_pos ha (radius_pos ..)).le]

lemma scaled_band (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    ENNReal.ofReal (proposalRate a j) * nu a (fullBand a j) =
      ENNReal.ofReal (2 * intensityBand a j) := by
  rw [band_mass ha,← ENNReal.ofReal_mul (proposalRate_pos ..).le]
  congr 1
  unfold proposalRate intensityBand width
  ring

end Randomized
end StableHeat.Selection

