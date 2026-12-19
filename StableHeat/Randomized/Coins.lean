import StableHeat.Randomized.Index
import Mathlib.Probability.Independence.InfinitePi

/-! Independent uniforms on (0,1), independent of the complete Poisson configuration. -/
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


open ProbabilityTheory
abbrev Coins := ℕ → ℝ
def uniform : Measure ℝ := volume.restrict (Ioo 0 1)
instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ioo]

def coins : Measure Coins := Measure.infinitePi (fun _ : ℕ => uniform)
instance coin_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance
def sample (a : ℝ) := (base a).prod coins
instance sample_prob (a) : IsProbabilityMeasure (sample a) := by unfold sample; infer_instance

lemma independent (a) : IndepFun Prod.fst Prod.snd (sample a) :=
  indepFun_prod (X := fun ω : World => ω) (Y := fun u : Coins => u) measurable_id' measurable_id'

lemma iid : iIndepFun (fun i u => u i) coins :=
  iIndepFun_infinitePi (P := fun _ : ℕ => uniform) (X := fun _ v => v) (fun _ => measurable_id')

lemma marginal (i : ℕ) : MeasurePreserving (fun u => u i) coins uniform :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => uniform) i

lemma in_range : ∀ᵐ u ∂coins, ∀ i, u i ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.mpr fun i => (marginal i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)

lemma mextract {f : E → Coins} {k : E → ℕ} (hf : Measurable f) (hk : Measurable k) :
    Measurable fun e => f e (k e) :=
  (measurable_from_prod_countable_right (f := fun z : ℕ × Coins => z.2 z.1)
    fun i => measurable_pi_apply i).comp (hk.prodMk hf)

lemma below (i : ℕ) (hx : x ≤ 1) : coins {u | u i < x} = ENNReal.ofReal x := by
  have he : Iio x ∩ Ioo (0:ℝ) 1 = Ioo 0 x := by
    ext v
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hx⟩⟩
  rw [show {u : Coins | u i < x} = (fun u : Coins => u i) ⁻¹' Iio x from rfl,
    (marginal i).measure_preimage measurableSet_Iio.nullMeasurableSet,
    uniform,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ioo,sub_zero]

lemma below_pair (hi : i ≠ j) (hx : x ≤ 1) (hy : y ≤ 1) :
    coins {u | u i < x ∧ u j < y} = ENNReal.ofReal x * ENNReal.ofReal y :=
  ((iid.indepFun hi).measure_inter_preimage_eq_mul (Iio x) (Iio y)
    measurableSet_Iio measurableSet_Iio).trans (congrArg₂ (· * ·) (below i hx) (below j hy))

end Randomized
end StableHeat.Selection

