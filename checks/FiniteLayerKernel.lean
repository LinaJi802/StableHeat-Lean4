import checks.RecordPayment
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

lemma sf_finite_layers (κ : Kernel Ω Mark) (hf : ∀ w, κ w univ < ∞) :
    IsSFiniteKernel κ := by
  classical
  let D (n : ℕ) := {w | κ w univ ≤ n}
  have hD (n) : MeasurableSet (D n) :=
    measurableSet_le (Kernel.measurable_coe κ MeasurableSet.univ) measurable_const
  let η (n : ℕ) : Kernel Ω Mark :=
    ⟨fun w => if w ∈ disjointed D n then κ w else 0,
      Measurable.ite (MeasurableSet.disjointed hD n) κ.measurable measurable_const⟩
  have hη (n) : IsFiniteKernel (η n) := by
    refine ⟨n,by finiteness,fun w => ?_⟩
    change (if w ∈ disjointed D n then κ w else 0) univ ≤ n
    split
    · exact disjointed_subset D n (by assumption)
    simp
  refine ⟨η,hη,?_⟩
  ext w S hS
  have he : w ∈ ⋃ n, disjointed D n := by
    rw [iUnion_disjointed]
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hf w).ne
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp he
  rw [Kernel.sum_apply' _ _ hS,tsum_eq_single n]
  · change _ = (if w ∈ disjointed D n then κ w else 0) S
    rw [ite_eq_left hn]
  intro m hmn
  have hm : w ∉ disjointed D m := fun h => Set.disjoint_left.mp (disjoint_disjointed D hmn) h hn
  change (if w ∈ disjointed D m then κ w else 0) S = 0
  rw [ite_eq_right hm]
  rfl

def layerKernel (n : ℕ) : Kernel Record Mark :=
  ⟨fun R => (R.2.2 n : Measure Mark),
    measurable_subtypeVal.comp ((measurable_pi_apply n).comp measurable_snd.snd)⟩

lemma sf_records : IsSFiniteKernel (Kernel.sum layerKernel) := by
  have h (n) : IsSFiniteKernel (layerKernel n) :=
    sf_finite_layers _ (fun R => measure_lt_top (R.2.2 n : Measure Mark) univ)
  infer_instance

lemma raw_pay_meas {F : Poisson.Field Record} (hm : Measurable (uncurry F)) (a) :
    Measurable (pay a F) := by
  have := sf_records
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.sum layerKernel)).measurable.sub
    hm.stronglyMeasurable.integral_prod_right'.measurable

end StableHeat.Restart

#print axioms StableHeat.Restart.sf_finite_layers
#print axioms StableHeat.Restart.sf_records
#print axioms StableHeat.Restart.raw_pay_meas

