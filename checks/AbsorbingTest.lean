import checks.TransportTrace

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


def backward (a T : ℝ) (f : ℝ → ℝ) := SPDE.reverse T (functionV a f)

lemma primitive (ha : a ∈ Ioo (1:ℝ) 2) {f : ℝ → ℝ} (hf : Data f)
    (ht : t ∈ Icc b T) (x : ℝ) :
    traceField b (backward a T f) t x - traceField b (backward a T f) b x =
      ∫ r in Ioc b t, traceField b (sourcePower a (backward a T f)) r x := by
  let H := fun r => traceField b (sourcePower a (backward a T f)) r x
  have hs := sub_nonneg.mpr ht.1
  have hw := sub_nonneg.mpr ht.2
  have he := (hf.sol ha (T-t)).eqn ha (t-b) x
  rw [Growth.function_flow₀ ha hf hw hs, show t-b+(T-t) = T-b by ring] at he
  have h : (∫ r in Ioc 0 (t-b), P (t-b-r)
      (fun y => functionV a (functionV a f (T-t)) r y ^ a) x) =
      ∫ r in Ioc b t, H r := by
    have hr : (∫ r in Ioc 0 (t-b), H (t-r)) = ∫ r in Ioc b t, H r := by
      rw [← intervalIntegral.integral_of_le hs,intervalIntegral.integral_comp_sub_left H t,
        sub_sub_cancel,sub_zero,intervalIntegral.integral_of_le ht.1]
    refine Eq.trans ?_ hr
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    dsimp only [H,traceField,sourcePower,backward,SPDE.reverse]
    rw [Growth.function_flow₀ ha hf hw hr.1.le,show r+(T-t) = T-(t-r) by ring,
      show t-b-r=t-r-b by ring]
    rfl
  rw [h] at he
  rw [traceField,traceField,sub_self,P_zero]
  unfold backward SPDE.reverse
  change P (t-b) (functionV a f (T-t)) x - functionV a f (T-b) x = ∫ r in Ioc b t, H r
  linarith only [he]

/-- Backward absorption solves the required moving-test identity even for
merely continuous terminal data. The derivative here is that of the heat trace. -/
theorem moving (ha : a ∈ Ioo (1:ℝ) 2) {f : ℝ → ℝ} (hf : Data f)
    (hc : Continuous f) (T : ℝ) :
    Moving T (backward a T f) (sourcePower a (backward a T f)) := by
  let W := backward a T f
  let R := sourcePower a W
  have he : SPDE.Field W := (field_function hf ha hc).turn T
  have hk : 0 ≤ a := (zero_lt_one.trans ha.1).le
  have hg : SPDE.Field R := he.power hk (fun r => (hf.sol ha (T-r)).nn)
  have hW : Continuous (Function.uncurry W) :=
    (joint ha hf hc).comp
      (show Continuous (fun z : ℝ × ℝ => (T-z.1,z.2)) by fun_prop)
  have hR : Continuous (Function.uncurry R) := hW.rpow_const (fun _ => Or.inr hk)
  refine ⟨he.bb,hg.bb,fun μ b => (ctrace he hW μ b).continuousOn,
    fun μ b => (ctrace hg hR μ b).continuousOn,?_⟩
  intro μ b r hr
  have h := ctrace hg hR μ b
  have d := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable b r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine (d.add_const (trace μ b W b)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  rw [intervalIntegral.integral_of_le ht.1.le]
  exact sub_eq_iff_eq_add.mp ((trace_field he hW b).evaluate (trace_field hg hR b)
    (primitive ha hf (Ioo_subset_Icc_self ht)) μ)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.moving

