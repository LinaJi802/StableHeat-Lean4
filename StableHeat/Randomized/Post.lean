import StableHeat.Randomized.Tax

/-! Conditioning on a proposal with a real-valued previsible weight. -/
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


lemma future_weight {Z : World → ℝ≥0∞} {X : World → E} {ψ : E → World → ℝ≥0∞}
    (ht : 0 ≤ t) (hz : Measurable[flow a t] Z) (hm : Measurable[flow a t] X)
    (hf : Measurable (uncurry ψ)) :
    (∫⁻ ω, Z ω * ψ (X ω) (future a t ω) ∂base a) =
      ∫⁻ ω, Z ω * (∫⁻ w, ψ (X ω) w ∂base a) ∂base a := by
  let φ := fun v : ℝ≥0∞ × E => fun w => v.1 * ψ v.2 w
  have hφ : Measurable (uncurry φ) :=
    measurable_fst.fst.mul (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  refine (future_lintegral ht (hz.prodMk hm) hφ).trans ?_
  exact lintegral_congr fun ω => lintegral_const_mul _
    (hf.comp (measurable_const.prodMk measurable_id'))

lemma post_mean (U : Rule) (a d μ p t x) (ht : 0 ≤ p.1) (hL : 0 ≤ L) :
    (∫⁻ ω, ENNReal.ofReal (chance U a d μ ω p)*ENNReal.ofReal
      (flicker (L*Cut.density a d (post a d μ ω p) t (future a p.1 ω) x)) ∂base a) =
    ∫⁻ ω, ENNReal.ofReal (chance U a d μ ω p)*ENNReal.ofReal (flat a d (post a d μ ω p) L t x) ∂base a := by
  let φ := fun ν w => ENNReal.ofReal (flicker (L*Cut.density a d ν t w x))
  have hm : Measurable (uncurry φ) := (flicker_ct.measurable.comp (measurable_const.mul
    (Cut.mlimit_of a d measurable_fst measurable_snd measurable_const
      measurable_const).ennreal_toReal)).ennreal_ofReal
  refine (future_weight ht (chance_past U a d μ p).ennreal_ofReal (post_past a d μ p) hm).trans ?_
  refine lintegral_congr fun ω => congrArg (ENNReal.ofReal (chance U a d μ ω p) * ·) ?_
  exact (ofReal_integral_eq_lintegral_ofReal (flat_int _ _ _ _ _ hL)
    (ae_of_all _ fun w => flicker_nn (mul_nonneg hL (Cut.density_nn ..)))).symm

end Randomized
end StableHeat.Selection

