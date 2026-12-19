import StableHeat.Cross.Hit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Localized maximal inequality for the martingale with terminal value X,
on any countable grid of nonnegative times. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
open Cross
variable {I : ℝ → Ω → ℝ} {D : Set ℝ}

def crossing (D : Set ℝ) (I : ℝ → Ω → ℝ) (v : ℝ) :=
  hit D (fun t => {w | v < |I t w|}) (fun _ => univ) 0

lemma crossing_meas (hd : D.Countable) (hm : ∀ t ∈ D, Measurable[ℱ t] (I t)) (v) :
    MeasurableSet (crossing D I v) :=
  mhit hd (fun t ht => ℱ.le _ _ (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hm t ht)))) (fun _ => MeasurableSet.univ) 0

lemma grid_bound (hd : D.Countable) (ht : D ⊆ Ici 0)
    (hm : ∀ t ∈ D, Measurable[ℱ t] (I t)) (hi : Integrable X P)
    (he : ∀ t ∈ D, I t =ᵐ[P] P[X | ℱ t]) (hv : 0 < v) :
    v*P.real (crossing D I v) ≤ ∫ w in crossing D I v, |X w| ∂P := by
  let E := crossing D I v
  let g := E.indicator (fun w => |X w|)
  have hE : MeasurableSet E := crossing_meas hd hm v
  have hg : Integrable g P := hi.abs.indicator hE
  have hn : ∀ w, 0 ≤ v⁻¹*g w := fun w => mul_nonneg (inv_pos.mpr hv).le
    (indicator_nonneg (fun _ _ => abs_nonneg _) w)
  have hu (t) (ht : t ∈ D) : MeasurableSet[ℱ t] {w | v < |I t w|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm t ht))
  rw [← le_inv_mul_iff₀ hv,← integral_indicator hE,← integral_const_mul]
  rw [← setIntegral_univ (μ := P) (f := fun w => v⁻¹*g w),← univ_inter (crossing D I v)]
  refine hit_bound hd hu (show Antitone (fun _ : ℝ => (univ : Set Ω)) from
    fun _ _ _ => Subset.rfl) (hg.const_mul _) hn ?_ (s := 0) MeasurableSet.univ
  intro t ht' A hA ha
  rw [inter_univ,integral_const_mul,le_inv_mul_iff₀ hv,mul_comm,← smul_eq_mul,← setIntegral_const]
  have hA' := ℱ.le t A hA
  have hs : A ⊆ E := fun w hw => ⟨t,ht',ht ht',ha hw,mem_univ _⟩
  have hx : (∫ w in A, g w ∂P) = ∫ w in A, |X w| ∂P :=
    setIntegral_congr_fun hA' fun _ hw => indicator_of_mem (hs hw) _
  rw [hx]
  refine le_trans ?_ (setIntegral_abs_condExp_le (μ := P) hA X)
  refine integral_mono_ae (integrable_const _) integrable_condExp.abs.integrableOn ?_
  filter_upwards [ae_restrict_mem hA',ae_restrict_of_ae (he t ht')] with w hw hw'
  rw [← hw']
  exact le_of_lt (ha hw)

end StableHeat.Poisson
