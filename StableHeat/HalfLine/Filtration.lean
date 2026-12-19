import StableHeat.Counting.Process
import StableHeat.Solution
import Mathlib.Probability.Process.Predictable

/-! Pass between real and nonnegative time without changing any information available at a nonnegative time. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

def shorten (ℱ : Filtration ℝ m) : Filtration ℝ≥0 m :=
  ⟨fun t => ℱ (t:ℝ),fun _ _ h => ℱ.mono h,fun _ => ℱ.le _⟩

def extendTime (𝓖 : Filtration ℝ≥0 m) : Filtration ℝ m :=
  ⟨fun t => 𝓖 t.toNNReal,fun _ _ h => 𝓖.mono (Real.toNNReal_mono h),fun _ => 𝓖.le _⟩

@[simp] lemma shorten_apply (ℱ : Filtration ℝ m) (r : ℝ≥0) : shorten ℱ r = ℱ (r:ℝ) := rfl
@[simp] lemma extend_apply (𝓖 : Filtration ℝ≥0 m) (t) : extendTime 𝓖 t = 𝓖 t.toNNReal := rfl

@[simp] lemma shorten_extend (𝓖 : Filtration ℝ≥0 m) : shorten (extendTime 𝓖) = 𝓖 := by
  apply Filtration.ext
  funext t
  change 𝓖 (t:ℝ).toNNReal = 𝓖 t
  simp

lemma extend_shorten (ℱ : Filtration ℝ m) (ht : 0 ≤ t) :
    extendTime (shorten ℱ) t = ℱ t := by simp [ht]

lemma le_extend_shorten (ℱ : Filtration ℝ m) : ℱ ≤ extendTime (shorten ℱ) :=
  fun t => ℱ.mono (Real.le_coe_toNNReal t)

instance [h : ℱ.IsComplete P] : (shorten ℱ).IsComplete P :=
  ⟨fun _ he _ => h.measurableSet_of_null he _⟩

instance [h : 𝓖.IsComplete P] : (extendTime 𝓖).IsComplete P :=
  ⟨fun _ he _ => h.measurableSet_of_null he _⟩

instance [h : ℱ.IsRightContinuous] : (shorten ℱ).IsRightContinuous := by
  refine ⟨fun t => le_trans ?_ (h.RC (t:ℝ))⟩
  rw [Filtration.rightCont_eq,Filtration.rightCont_eq]
  refine le_iInf₂ fun r hr => ?_
  have hu := t.coe_nonneg.trans hr.le
  have ht : t < r.toNNReal := by
    change (t:ℝ) < (r.toNNReal:ℝ)
    rwa [Real.coe_toNNReal _ hu]
  exact iInf₂_le_of_le _ ht (by simp [hu])

instance [h : 𝓖.IsRightContinuous] : (extendTime 𝓖).IsRightContinuous := by
  refine ⟨fun t => le_trans ?_ (h.RC t.toNNReal)⟩
  rw [Filtration.rightCont_eq,Filtration.rightCont_eq]
  refine le_iInf₂ fun r hr => ?_
  have ht : t < (r:ℝ) := (Real.le_coe_toNNReal t).trans_lt hr
  exact iInf₂_le_of_le _ ht (by simp)

end StableHeat.HalfLine

