import StableHeat.Randomized.Packing
import Mathlib.MeasureTheory.SetAlgebra

/-! Testing equality of the complete configurations by a countable generating algebra. Almost every atom is restored by inserting it back into its canonical bin. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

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
variable {u u' : Coins} {g₀ : E → Coins}


open MeasurableSpace in
lemma mworld_eq {w' : E → World} (hw : Measurable w) (hw' : Measurable w') :
    MeasurableSet {e | w e = w' e} := by
  let A := generateSetAlgebra (countableGeneratingSet Mark)
  have hc : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have ha : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  have hg : (inferInstance : MeasurableSpace Mark) = generateFrom A := by
    rw [show generateFrom A = _ from generateFrom_generateSetAlgebra_eq,
      generateFrom_countableGeneratingSet]
  have hp : IsPiSystem A := fun _ hs _ ht _ => ha.inter_mem hs ht
  have he : {e | w e = w' e} = ⋂ i : ℕ, ⋂ s ∈ A,
      {e | (w e i : Measure Mark) s = (w' e i : Measure Mark) s} := by
    ext e
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · intro h i s _
      rw [h]
    intro h
    funext i
    apply FiniteMeasure.toMeasure_injective
    exact ext_of_generate_finite A hg hp (h i) (h i _ ha.univ_mem)
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter hc fun s hs => ?_
  have hm : MeasurableSet s := hg.ge _ (measurableSet_generateFrom hs)
  exact measurableSet_eq_fun ((Measure.measurable_coe hm).comp
    (measurable_subtypeVal.comp (hw.eval (a := i)))) ((Measure.measurable_coe hm).comp
      (measurable_subtypeVal.comp (hw'.eval (a := i))))

lemma restore_ae (a) :
    ∀ᵐ ω ∂base a, ∀ᵐ p ∂N ω, mark a (wipe p.1 ω) p = ω := by
  refine ae_points (m := intensity a) (F := fun ω p => mark a (wipe p.1 ω) p = ω) ?_ ?_
  · exact (mworld_eq (madd _ (mwipe measurable_snd.fst measurable_fst) measurable_snd)
      measurable_fst).compl
  filter_upwards with p
  filter_upwards [wipe_ae a p.1] with ω hw
  rw [wipe_current,hw]

lemma at_atom {m : Measure Mark} {F : Mark → Prop}
    (h : ∀ᵐ p ∂m, F p) (hp : m {p} ≠ 0) : F p := by
  by_contra hn
  exact hp (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp h))

lemma candidates_restore (a j) :
    ∀ᵐ ω ∂base a, ∀ S, Candidates a j ω S → ∀ p ∈ S, mark a (wipe p.1 ω) p = ω := by
  filter_upwards [restore_ae a] with ω hw S hs p hp
  exact at_atom hw (by rw [hs.atom hp]; exact one_ne_zero)

end Randomized
end StableHeat.Selection

