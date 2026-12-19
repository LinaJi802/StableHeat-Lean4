import checks.DiscountAtLeft


noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory Function
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy
open scoped ENNReal NNReal
variable {a d T L t s r b x y : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {A : Set World}

theorem drift_representation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ F) :
    ∀ᵐ ω ∂base a, ∀ t,
      compensated a d μ F t ω =
        value a d μ F ω t - ∫ r in Ioc 0 t, leftDrift a d μ F ω r := by
  filter_upwards [left_drift_eq ha hd μ F] with ω hw t
  have he : (leftDrift a d μ F ω) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => -loss a d μ F ω s) :=
    ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1) hw
  rw [integral_congr_ae he,integral_neg,sub_neg_eq_add,compensated]

/-- Even for the actual cutoff process, without passing to the limit in d,
the predictable drift has exactly the sign stated in the manuscript. -/
theorem cutoff_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    (hT : 0 ≤ T) (hf : Data f) (hc : Continuous f) :
    let V := backward a T f
    ∃ Z : ℝ → World → ℝ,
      Martingale (fun i : Icc (0:ℝ) T => Z i.val)
        (Growth.Horizon.during (flow a) T) (base a) ∧
      ∀ᵐ ω ∂base a, IntegrableOn (leftDrift a d μ V ω) (Ioc 0 T) ∧
        ∀ t ∈ Icc 0 T, exp (-SPDE.eval (state a d μ t ω) (V t)) =
          Z t ω + ∫ r in Ioc 0 t, leftDrift a d μ V ω r := by
  intro V
  have hv := moving ha hf hc T
  have hF : Field V := (field_function hf ha hc).turn T
  obtain ⟨C,_,hC⟩ := hF.bound
  have hn : ∀ t x, 0 ≤ V t x := fun t => (hf.sol ha (T-t)).nn
  refine ⟨compensated a d μ V,compensated_martingale ha hd μ hv hF.meas hn hC,?_⟩
  filter_upwards [(dynkin ha hd μ hT hv hF.meas hn hC).2.2,
    drift_representation ha hd μ V,left_drift_eq ha hd μ V] with ω hi he hw
  have hr : Ioc 0 T ⊆ Ioi 0 := fun _ h => h.1
  refine ⟨hi.1.neg.congr (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hr hw)),fun t _ => ?_⟩
  rw [he t,sub_add_cancel]
  rfl

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.drift_representation
#print axioms StableHeat.Cut.Laplace.cutoff_drift

