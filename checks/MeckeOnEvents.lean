import checks.LossEstimate
import checks.AbsorbingTest
import checks.StateJumps


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

lemma past_mecke {U V : World → Mark → ℝ}
    (hA : MeasurableSet[flow a s] A) (hm : Measurable (uncurry U))
    (hi : Integrable (uncurry V) ((base a).prod (intensity a)))
    (he : (fun q : World × Mark => U (mark a q.1 q.2) q.2)
      =ᵐ[(base a).prod (intensity a)] uncurry V)
    (hz : ∀ ω p, p.1 ≤ s → V ω p = 0) :
    ∫ ω in A, sumN U ω ∂base a = ∫ ω in A, price a V ω ∂base a := by
  let W (ω : World) (p : Mark) := A.indicator (fun z => U z p) ω
  let E : Set (World × Mark) := Prod.fst ⁻¹' A
  have ha := (flow a).le _ _ hA
  have hE : MeasurableSet E := measurable_fst ha
  have hw : Measurable (uncurry W) := hm.indicator hE
  have hw' : (fun q : World × Mark => W (mark a q.1 q.2) q.2)
      =ᵐ[(base a).prod (intensity a)] E.indicator (uncurry V) := by
    filter_upwards [he] with q hq
    have hv : U (mark a q.1 q.2) q.2 = V q.1 q.2 := hq
    unfold W
    by_cases hr : s < q.2.1
    · have hl := hA.2 q.1 q.2 hr
      by_cases h : q.1 ∈ A
      · rw [indicator_of_mem (hl.mpr h),indicator_of_mem (show q ∈ E from h)]
        exact hv
      rw [indicator_of_notMem (mt hl.mp h),indicator_of_notMem (show q ∉ E from h)]
    have hv' := hv.trans (hz _ _ (not_lt.mp hr))
    have hz' : uncurry V q = 0 := hz _ _ (not_lt.mp hr)
    by_cases h : mark a q.1 q.2 ∈ A <;> by_cases h' : q.1 ∈ A <;>
      simp [E,h,h',hv',hz']
  have hx := (integral_transfer (intensity a) hw ((hi.indicator hE).congr hw'.symm)).2.2
  rw [integral_congr_ae hw',integral_prod _ (hi.indicator hE)] at hx
  rw [← integral_indicator ha,← integral_indicator ha]
  refine Eq.trans (integral_congr_ae ?_) (hx.trans (integral_congr_ae ?_))
  · filter_upwards with w
    by_cases h : w ∈ A <;> simp [W,h,sumN]
  filter_upwards with w
  by_cases h : w ∈ A <;> simp [E,h,price]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.past_mecke

