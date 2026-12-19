import checks.Reading

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint

def tally (M : Ω → Measure Mark) (D : Set Mark) (K : Ω × Mark → ℝ≥0∞) (w : Ω) :=
  ∫⁻ p in D, K (w,p) ∂M w

lemma box_sub {E : Set Mark} (hD : Box a 0 t D₀) (he : MeasurableSet E) (hs : E ⊆ D₀) :
    Box a 0 t E :=
  ⟨he,(measure_mono hs).trans_lt hD.finite,fun _ hp => hD.time _ (hs hp)⟩

namespace Reader
variable (RR : Reader a P ℱ M)
include RR

lemma finite_version (ht : 0 ≤ t) (hD : Box a 0 t D₀) :
    ∃ b : Ω → FiniteMeasure Mark, Measurable[ℱ t] b ∧
      ∀ᵐ w ∂P, (b w : Measure Mark) = (M w).restrict D₀ := by
  classical
  let W := fun w => (M w).restrict D₀
  let U := {w | IsFiniteMeasure (W w)}
  let _ := RR.complete
  have hU : MeasurableSet[ℱ t] U := by
    rw [← compl_compl U]
    exact (RR.complete.measurableSet_of_null (ae_iff.mp (RR.finite ht hD)) _).compl
  let b : Ω → FiniteMeasure Mark := fun w => if h : IsFiniteMeasure (W w) then (⟨W w,h⟩ : FiniteMeasure Mark) else ⟨0,inferInstance⟩
  have hb : Measurable[ℱ t] (fun w => (b w : Measure Mark)) := by
    have hm : Measurable[ℱ t] W := by
      refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
      simp only [W,Measure.restrict_apply hE]
      exact RR.observable ht (box_sub hD (hE.inter hD.measurable) inter_subset_right)
    let _ := ℱ t
    have eq : (fun w => (b w : Measure Mark)) =
        (fun w => if w ∈ U then W w else 0) := by
      funext w
      by_cases h : IsFiniteMeasure (W w) <;> simp [b,U,h]
    rw [eq]
    exact hm.ite hU measurable_const
  refine ⟨b,Measurable.subtype_mk hb,?_⟩
  filter_upwards [RR.finite ht hD] with w hw
  simp [b,W,hw]

theorem adapted (ht : 0 ≤ t) (hD : Box a 0 t D₀) (hK : MarkTest ℱ K) :
    Measurable[ℱ t] (tally M D₀ K) := by
  obtain ⟨b,hb,he⟩ := RR.finite_version ht hD
  have hf := @Cloud.mbin Mark Ω _ (ℱ t) b hb
    (fun w p => K (w,min p.1 t,p.2)) (hK.capped t)
  let _ := RR.complete
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hf hA) ?_
  filter_upwards [he] with w hw
  simp only [mem_preimage,tally,hw]
  suffices hh : (∫⁻ p in D₀, K (w,p) ∂M w) =
      ∫⁻ p in D₀, K (w,min p.1 t,p.2) ∂M w by rw [hh]
  exact lintegral_congr_ae ((ae_restrict_mem hD.measurable).mono fun p hp =>
    by simp [min_eq_left (hD.time _ hp).2])

end Reader

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Reader.finite_version
#print axioms StableHeat.Growth.Sampling.Reader.adapted

