import checks.SuccessAtPause
import StableHeat.Chain.Center

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

variable {E F : Set World}

lemma past_measure (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : Ordered v)
    (hs : 0 ≤ s) (ht : s ≤ t) (hz : 0 ≤ z)
    (hA : MeasurableSet[flow a s] A) (hF : MeasurableSet[flow a s] F)
    (he : ∀ᵐ w ∂base a, w ∈ E → w ∈ A ∧ z ≤ net (evolve a d v t w)) :
    (base a).real (F ∩ E) * z ≤ ∫ w in F ∩ A, net (evolve a d v s w) ∂base a := by
  let G := (F ∩ A) ∩ {w | z ≤ net (evolve a d v t w)}
  have hm : (base a).real (F ∩ E) ≤ (base a).real G := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with w hw h
    exact ⟨⟨h.1,(hw h.2).1⟩,(hw h.2).2⟩
  rw [← fair_net ha hd v hs ht (hF.inter hA)]
  exact (mul_le_mul_of_nonneg_right hm hz).trans
    (charge_net ha hd hv (hs.trans ht) ((flow a).le _ _ (hF.inter hA)) hz (fun _ h => h))

lemma terminal_conditional (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : Ordered v)
    (hs : 0 ≤ s) (ht : s ≤ t) (hz : 0 < z)
    (hE : MeasurableSet E) (he : ∀ᵐ w ∂base a, w ∈ E → z ≤ net (evolve a d v t w)) :
    ∀ᵐ w ∂base a, (base a)[E.indicator (fun _ => (1:ℝ)) | flow a s] w ≤
        net (evolve a d v s w) / z := by
  have hi : Integrable (fun w => net (evolve a d v s w)) (base a) := (hv.mean ha hd hs).1.int
  refine past_le (ℱ := flow a) (s := s) stronglyMeasurable_condExp.measurable
    ((excess_meas a d v.1 v.2 s).div_const z) integrable_condExp (hi.div_const z) ?_
  intro F hF
  rw [setIntegral_condExp ((flow a).le s) ((integrable_const _).indicator hE) hF,
    setIntegral_indicator hE,setIntegral_const,smul_eq_mul,mul_one,integral_div,le_div_iff₀ hz]
  have hh := past_measure ha hd hv hs ht hz.le MeasurableSet.univ hF
    (he.mono fun w hw h => ⟨trivial,hw h⟩)
  rw [inter_univ] at hh
  exact hh

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.past_measure
#print axioms StableHeat.Cut.Concentration.terminal_conditional

