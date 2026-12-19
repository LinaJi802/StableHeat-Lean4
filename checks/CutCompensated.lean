import checks.CutLossMeasurable
import checks.HorizonReciprocal


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

variable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
  (hv : Moving T F (sourcePower a F)) (hm : Measurable (uncurry F))
  (hn : ∀ r x, 0 ≤ F r x) (hB : ∀ r x, |F r x| ≤ b)
include ha hd hv hm hn hB

lemma compensated_value (ht : t ∈ Icc 0 T) :
    compensated a d μ F t =ᵐ[base a] fun ω =>
      transform (F 0) μ + noiseTerm a d μ t F ω := by
  filter_upwards [(dynkin ha hd μ ht.1 (restrict_test hv ht.2) hm hn hB).2.2] with ω hw
  rw [compensated,← hw.2]
  ring

lemma compensated_int (ht : t ∈ Icc 0 T) :
    Integrable (compensated a d μ F t) (base a) :=
  ((integrable_const _).add (dynkin ha hd μ ht.1 (restrict_test hv ht.2) hm hn hB).1).congr
    (compensated_value ha hd μ hv hm hn hB ht).symm

lemma compensated_on (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, compensated a d μ F s ω ∂base a) =
      ∫ ω in A, compensated a d μ F t ω ∂base a := by
  have he := hst.trans ht
  have hu := hs.trans hst
  have hi := (dynkin ha hd μ hs (restrict_test hv he) hm hn hB).1
  have hj := (dynkin ha hd μ hu (restrict_test hv ht) hm hn hB).1
  rw [integral_congr_ae (ae_restrict_of_ae (compensated_value ha hd μ hv hm hn hB ⟨hs,he⟩)),
    integral_congr_ae (ae_restrict_of_ae (compensated_value ha hd μ hv hm hn hB ⟨hu,ht⟩)),
    integral_add (integrable_const _) hi.integrableOn,integral_add (integrable_const _) hj.integrableOn,
    noise_on ha hd μ hv hm hn hB hs hst ht hA]


theorem compensated_martingale :
    Martingale (fun i : Icc (0:ℝ) T => compensated a d μ F i.val)
      (Growth.Horizon.during (flow a) T) (base a) := by
  refine ⟨fun i => (compensated_read a d μ i.val hm).stronglyMeasurable,?_⟩
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le i.val)
    (compensated_int ha hd μ hv hm hn hB j.property)
    (fun _ _ _ => (compensated_int ha hd μ hv hm hn hB i.property).integrableOn)
    (fun _ hA _ => compensated_on ha hd μ hv hm hn hB i.property.1 hij j.property.2 hA)
    (compensated_read a d μ i.val hm).aestronglyMeasurable).symm

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.compensated_value
#print axioms StableHeat.Cut.Laplace.compensated_int
#print axioms StableHeat.Cut.Laplace.compensated_on
#print axioms StableHeat.Cut.Laplace.compensated_martingale

