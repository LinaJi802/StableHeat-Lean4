import StableHeat.Integrals.Version
import StableHeat.Integrals.Estimate

/-!
# Existence and indistinguishability of the local compensated integral

The path and density assumptions alone suffice for this construction.
There is no expectation bound on the initial process and the weak equation
is not assumed.
-/
noncomputable section
namespace StableHeat.HalfLine
open Real Set MeasureTheory ProbabilityTheory Filter Topology Function Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {φ : ℝ → ℝ} {T : ℝ≥0}

variable [IsProbabilityMeasure P] {I J : ℝ≥0 → Ω → ℝ}

def IntegralProcess (R : Rain a P 𝓖) (u : SpaceDensity Ω) (φ : ℝ → ℝ)
    (I : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ w ∂P, IsCadlag (fun t => I t w)) ∧
  ∀ t, Compensated R t (input a u φ t) (I t)

lemma from_fixed (hi : ∀ t, Compensated R t (input a u φ t) (I t)) :
    Paper.HasValues R.extend.toNoise (fun r => u r.toNNReal) φ (fun r => I r.toNNReal) := by
  intro t ht
  have he := compensated_iff.mp (hi t.toNNReal)
  unfold input at he
  rw [Real.coe_toNNReal _ ht] at he
  exact he.toLocal

lemma IntegralProcess.extend (hi : IntegralProcess R u φ I) :
    Paper.IntegralProcess R.extend.toNoise (fun r => u r.toNNReal) φ (fun r => I r.toNNReal) :=
  ⟨hi.1.mono (fun _ hw => cadlag_iff.mp hw),fun t ht => (from_fixed hi.2 t ht).prob ht⟩

lemma IntegralProcess.adapted (hi : IntegralProcess R u φ I) : Adapted 𝓖 I := by
  intro t
  have he := (compensated_iff.mp (hi.2 t)).toLocal.adapted t.coe_nonneg
  change Measurable[𝓖 (t:ℝ).toNNReal] (I t) at he
  rwa [Real.toNNReal_coe] at he

theorem IntegralProcess.unique (hi : IntegralProcess R u φ I) (hj : IntegralProcess R u φ J) :
    ∀ᵐ w ∂P, ∀ t, I t w = J t w := by
  filter_upwards [hi.extend.unique hj.extend] with w hw t
  simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

theorem DensityPath.cadlag_integral (h : DensityPath P 𝓖 μ X u)
    (R : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test φ) :
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted 𝓖 I ∧ IntegralProcess R u φ I ∧
      ∀ J, IntegralProcess R u φ J → ∀ᵐ w ∂P, ∀ t, I t w = J t w := by
  obtain ⟨I,_,hi⟩ := h.integral R ha hf
  have hh := (from_fixed (I := I) (R := R) (u := u) (φ := φ) (fun t => (hi t).1)).regular
    h.extend ha hf
  let V := fun (t : ℝ≥0) (w : Ω) => Paper.rightValue (fun r => I r.toNNReal w) t
  have hV : IntegralProcess R u φ V := by
    refine ⟨?_,fun t => compensated_iff.mpr (hh.2 t t.coe_nonneg)⟩
    filter_upwards [hh.1] with w hw
    simpa only [max_eq_left (NNReal.coe_nonneg _)] using cadlag_down hw
  exact ⟨V,hV.adapted,hV,fun _ => hV.unique⟩

end StableHeat.HalfLine
