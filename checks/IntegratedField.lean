import checks.CoupledSolutions
import StableHeat.Area.Track

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

def amount (b : Lone 3) : ℝ :=
  ∫ z, b z * Area.window z ∂strip 3

lemma amount_lip : LipschitzWith 1 amount := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,NNReal.coe_one,Joint.distance_formula]
  exact Joint.test_gap (L1.integrable_coeFn x) (L1.integrable_coeFn y) Area.mwindow Area.window_le

def shift (z : Space) := |amount (first 3 z) - amount (second 3 z)|

lemma shift_cont : Continuous shift :=
  ((amount_lip.continuous.comp (first_cont 3)).sub
    (amount_lip.continuous.comp (second_cont 3))).abs

lemma area_from_field {X : SPDE.Path Ω} {u : SPDE.Density Ω} {B : Ω → Lone 3}
    (hp : SPDE.Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hr : Distribution P X u) (hb : Represents P u B) :
    (amount ∘ B) =ᵐ[P] Area.area X := by
  have hi : ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip 3) :=
    hb.mono fun w h => (L1.integrable_coeFn (B w)).congr h.symm
  refine EventuallyEq.trans ?_ (Area.area_field hp hn hr hi)
  filter_upwards [hb] with w hw
  exact integral_congr_ae (hw.symm.mono fun _ he => congrArg (· * _) he)

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}

lemma amount_before (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) :
    amount ∘ sampleField R μ 3 d =ᵐ[P] Area.area (R.path d μ) := by
  have h := R.regular ha hd μ
  exact area_from_field h.predictable h.nonneg h.represents (packed_represents (h.finite 3))

lemma shift_before (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (he : 0 < e) (μ : SPDE.State) :
    shift ∘ draw R μ d e =ᵐ[P] fun w =>
      |Area.area (R.path d μ) w - Area.area (R.path e μ) w| := by
  filter_upwards [amount_before R ha hd μ,amount_before R ha he μ] with w hw hv
  exact congrArg₂ (fun x y : ℝ => |x-y|) hw hv

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.amount_lip
#print axioms Manuscript.Mesh.Coupled.shift_cont
#print axioms Manuscript.Mesh.Coupled.area_from_field
#print axioms Manuscript.Mesh.Coupled.amount_before
#print axioms Manuscript.Mesh.Coupled.shift_before

