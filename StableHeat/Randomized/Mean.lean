import StableHeat.Randomized.Score

/-! Compensating the score on the entire box and computing the exact expected weight of proposals. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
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
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}


def projected (U : Rule) (a d : ℝ) (μ : State) (v : ℝ × ℝ) :=
  ∫⁻ ω, ENNReal.ofReal (rating U a d μ ω v.1 v.2) ∂base a

lemma mprojected (U a d μ) : Measurable (projected U a d μ) :=
  (mrating _ _ _ _ measurable_snd measurable_fst.fst
    measurable_fst.snd).ennreal_ofReal.lintegral_prod_right'

lemma projected_le (U a d μ v) : projected U a d μ v ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
  exact (ENNReal.ofReal_le_ofReal (rating_range ..).2).trans_eq ENNReal.ofReal_one

def scoreMean (U : Rule) (a d : ℝ) (μ : State) :=
  ∫⁻ v in box, projected U a d μ v ∂spacetime

lemma score_bound (U a d μ) : U.total a d μ ≤ scoreMean U a d μ := by
  refine (lintegral_mono' (Measure.restrict_mono slab_sub le_rfl) le_rfl).trans ?_
  refine lintegral_mono fun v => ?_
  refine (flag_integral (base a) (I := fun ω => ω ∈ U.gate a d μ v.1 v.2)
      (U.mgate a d μ measurable_id' measurable_const measurable_const)).symm.le.trans ?_
  apply lintegral_mono_ae
  filter_upwards [U.score_eq a d μ v.1] with ω he
  by_cases h : ω ∈ U.gate a d μ v.1 v.2
  · rw [yes h,rating_one ((he _).mpr h),ENNReal.ofReal_one]
  rw [no h]; exact zero_le

def proposed (U : Rule) (a d : ℝ) (μ : State) :=
  counts a fun ω p => ENNReal.ofReal (chance U a d μ ω p)

lemma propose_mean (ha : a ∈ Ioo (1:ℝ) 2) (U d μ) :
    proposed U a d μ = ENNReal.ofReal (2 * intensityBand a U.j) * scoreMean U a d μ := by
  rw [proposed,counts_eq _ (X := fun ω p => ENNReal.ofReal (chance U a d μ ω p))
    (mchance U a d μ measurable_fst measurable_snd).ennreal_ofReal,
    ← scaled_band ha,mul_assoc,scoreMean,← eligible_integral a U.j (mprojected U a d μ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  simp only [chance_current]
  by_cases hp : eligible a U.j p
  · rw [yes hp,one_mul,projected,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ω => by
      rw [chance,ite_eq_left hp,ENNReal.ofReal_mul (proposalRate_pos ..).le]
  simp [chance,hp,flag]

lemma propose_finite (ha : a ∈ Ioo (1:ℝ) 2) (U d μ) : proposed U a d μ ≠ ∞ := by
  rw [propose_mean ha]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (by simp [box_mass] : (∫⁻ _ in box, 1 ∂spacetime) ≠ ∞)
      (lintegral_mono (projected_le U a d μ)))

lemma propose_lower (ha : a ∈ Ioo (1:ℝ) 2)
    (h : ENNReal.ofReal (c * rarity a U.j) ≤ U.total a d μ) :
    ENNReal.ofReal (2*c*rate a) ≤ ENNReal.ofReal (weight a U.j) * proposed U a d μ := by
  rw [propose_mean ha]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (h.trans (score_bound ..)) _) _)
  rw [← ENNReal.ofReal_mul (mul_pos two_pos (intensityBand_pos ha _)).le,
    ← ENNReal.ofReal_mul (weight_pos ..).le,← rate_eq ha U.j]
  exact le_of_eq (by congr 1; ring)

end Randomized
end StableHeat.Selection

