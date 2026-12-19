import checks.SmoothedTestBound

noncomputable section
namespace StableHeat.Cut.Laplace
open Set Filter Topology Real MeasureTheory ProbabilityTheory SPDE Cloud Heat Levy
open scoped ENNReal NNReal

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C η D : ℝ}
local notation "ρ₀" => ρ a (Lambda a)

theorem error_of_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T)
    (hv : Moving T F (sourcePower a F)) (hm : Measurable (Function.uncurry F))
    (hn : ∀ t x, 0 ≤ F t x) (hB : ∀ r x, |F r x| ≤ b) {C : ℝ → ℝ}
    (hi : IntegrableOn C (Ioc 0 T)) (hc : ∀ r ∈ Ioo 0 T, ∀ ω, loss a d μ F ω r ∈ Icc 0 (mixed a d * C r)) :
    transform (F 0) μ - (∫ ω, value a d μ F ω T ∂base a) ∈
      Icc 0 (mixed a d * ∫ r in Ioc 0 T, C r) := by
  obtain ⟨hnz,hmean,he⟩ := dynkin ha hd μ hT hv hm hn hB
  let Z := fun ω => transform (F 0) μ - value a d μ F ω T
  have iz : Integrable Z (base a) := (integrable_const _).sub (value_int a d μ T hm (hn T))
  have ez : transform (F 0) μ - (∫ ω, value a d μ F ω T ∂base a) =
      ∫ ω, Z ω + noiseTerm a d μ T F ω ∂base a := by
    rw [integral_add iz hnz,hmean,add_zero,show Z = _ from
      (rfl : Z = fun ω => transform (F 0) μ - value a d μ F ω T)]
    simp only [Z,integral_sub (integrable_const _) (value_int a d μ T hm (hn T)),
      integral_const,probReal_univ,one_smul]
  have hh : ∀ᵐ ω ∂base a, Z ω + noiseTerm a d μ T F ω ∈
      Icc 0 (mixed a d * ∫ r in Ioc 0 T, C r) := by
    filter_upwards [he] with ω hw
    unfold Z
    rw [hw.2,← integral_const_mul]
    have sub : ∀ᵐ r ∂volume.restrict (Ioc 0 T), r ∈ Ioo 0 T := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    exact ⟨integral_nonneg_of_ae (sub.mono fun r hr =>
      (hc r hr ω).1),
      integral_mono_ae hw.1 (hi.const_mul _) (sub.mono fun r hr =>
        (hc r hr ω).2)⟩
  rw [ez]
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),?_⟩
  simpa using integral_mono_ae (iz.add hnz) (integrable_const _) (hh.mono fun _ h => h.2)

theorem regularized_test (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hb : 0 < b) (x : ℝ) :
    transform (functionV a (fun y => L * heatTest b x y) T) μ -
      (∫ ω, exp (-(L * M b x (state a d μ T ω))) ∂base a) ∈
      Icc 0 (mixed a d * (2 * L * Form.Z * √T)) := by
  let f := fun y => L * heatTest b x y
  have hf : Data f := (heatTest_data hb x).scale hL
  have hc : Continuous f := continuous_const.mul (Joint.heat_cont _ _)
  have hv := moving ha hf hc T
  obtain ⟨C,hC⟩ := hf.bound
  have hn : ∀ t x, 0 ≤ backward a T f t x := fun t => (hf.sol ha (T-t)).nn
  have he : ∀ t x, |backward a T f t x| ≤ C := fun t => hf.estimate ha hC (T-t)
  have hu : ∀ r ∈ Ioo 0 T, ∀ ω,
      loss a d μ (backward a T f) ω r ∈ Icc 0 (mixed a d * peak L T r) := by
    intro r hr ω
    have ht := sub_pos.mpr hr.2
    have hs := test_drift ha hd hL hb ht x (state a d μ r ω)
    refine ⟨(drift_norm ha hd _ (hv.bb r) (hn r)).1,(hs.1.trans hs.2).trans_eq ?_⟩
    rw [peak,coefficient]
    ring
  have h := error_of_drift ha hd μ hT hv ((field_function hf ha hc).turn T).meas hn he
    (peak_integral L hT).1 hu
  rw [(peak_integral L hT).2] at h
  simpa only [backward,SPDE.reverse,sub_zero,value,sub_self,functionV_zero,
    transform,f,eval_scale,M] using h

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.error_of_drift
#print axioms StableHeat.Cut.Laplace.regularized_test

