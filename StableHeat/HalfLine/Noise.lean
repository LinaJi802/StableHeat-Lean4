import StableHeat.HalfLine.Filtration
import StableHeat.Counting.Main

/-! Adapted Poisson counting measures on usual filtrations indexed by nonnegative real time. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

open Counting (poisson later)

structure Rain (a : ℝ) (P : Measure Ω) (𝓖 : Filtration ℝ≥0 m) where
  N : Ω → Measure Mark
  usual : 𝓖.IsRightContinuous
  complete : 𝓖.IsComplete P
  measurable : Measurable N
  support : ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, 0 < p.1 ∧ 0 < p.2.2
  adapted : ∀ (t : ℝ≥0) (B : Set Mark), MeasurableSet B →
    (∀ p ∈ B, p.1 ∈ Ioc 0 (t:ℝ)) → Measurable[𝓖 t] (fun ω => N ω B)
  counts : ∀ B : Set Mark, MeasurableSet B → intensity a B < ∞ →
    P.map (fun ω => N ω B) = poisson (intensity a B)
  disjoint : ∀ {ι : Type} [Fintype ι] (B : ι → Set Mark), (∀ i, MeasurableSet (B i)) →
    (∀ i, intensity a (B i) < ∞) → Pairwise (Disjoint on B) →
    iIndepFun (fun i ω => N ω (B i)) P
  future : ∀ s : ℝ≥0, Indep (𝓖 s) (MeasurableSpace.comap (later s ∘ N) inferInstance) P

def Rain.extend (R : Rain a P 𝓖) : Counting.Rain a P (extendTime 𝓖) := by
  let _ := R.usual
  let _ := R.complete
  refine ⟨R.N,inferInstance,inferInstance,R.measurable,R.support,?_,R.counts,R.disjoint,?_⟩
  · intro t ht B hB he
    exact R.adapted t.toNNReal B hB (by rwa [Real.coe_toNNReal _ ht])
  intro s hs
  have h := R.future s.toNNReal
  rw [Real.coe_toNNReal _ hs] at h
  exact h

def down (R : Counting.Rain a P ℱ) : Rain a P (shorten ℱ) := by
  let _ := R.usual
  let _ := R.complete
  exact ⟨R.N,inferInstance,inferInstance,R.measurable,R.support,fun t => R.adapted t.coe_nonneg,
    R.counts,R.disjoint,fun s => R.future s s.coe_nonneg⟩

lemma unchanged (R : Rain a P 𝓖) : R.extend.N = R.N := rfl
lemma unchanged_down (R : Counting.Rain a P ℱ) : (down R).N = R.N := rfl

variable [IsProbabilityMeasure P]

lemma integral_down {R : Counting.Rain a P ℱ} {F : Poisson.Field Ω} {Z : Ω → ℝ}
    (h : ProbIntegral R.toNoise s t F Z) :
    ProbIntegral (down R).extend.toNoise s t F Z := by
  obtain ⟨hm,hf,D,hD,h₁,h₂⟩ := h
  have he (r) : Measurable[extendTime (shorten ℱ) r,ℱ r] (id : Ω → Ω) :=
    fun _ h => le_extend_shorten ℱ r _ h
  exact ⟨hm,hf,D,fun n => (hD n).pull (proj := id) he,h₁,h₂⟩

end StableHeat.HalfLine

