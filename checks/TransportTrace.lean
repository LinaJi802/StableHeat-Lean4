import checks.LossEstimate
import StableHeat.Wake.Flow

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


open Function

/-- Joint continuity, including at zero time and for the constant extension to
negative times. The argument only needs bounded continuous nonnegative data. -/
lemma joint (ha : a ∈ Ioo (1:ℝ) 2) {f : ℝ → ℝ} (h : Data f) (hc : Continuous f) :
    Continuous (uncurry (functionV a f)) := by
  obtain ⟨B,hb⟩ := h.bound
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨t,x⟩
  let A := fun z : ℝ × ℝ => P z.1 (fun y => |f (z.2+y)-f (x+y)|) 0
  have hA : ContinuousAt A (t,x) := by
    refine continuousAt_of_dominated
      (F := fun z : ℝ × ℝ => fun y => |f (z.2+(0+√z.1*y))-f (x+(0+√z.1*y))|)
      (bound := fun _ => B+B) (.of_forall fun z =>
        (((h.translation z.2).toBB.sub (h.translation x).toBB).norm.integral z.1 0).aestronglyMeasurable)
      (.of_forall fun _ => ae_of_all _ fun _ => ?_) (integrable_const _)
      (ae_of_all _ fun _ => by fun_prop)
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have h0 : A (t,x) = 0 := by simp [A]
  have ht : Tendsto (fun z : ℝ × ℝ => functionV a f z.1 x) (𝓝 (t,x)) (𝓝 (functionV a f t x)) :=
    (h.continuous_time ha hc x).continuousAt.tendsto.comp continuousAt_fst.tendsto
  have he : Tendsto (fun z : ℝ × ℝ => functionV a f z.1 z.2 - functionV a f z.1 x)
      (𝓝 (t,x)) (𝓝 0) := by
    refine squeeze_zero_norm (fun z => ?_) (h0 ▸ hA.tendsto : Tendsto A (𝓝 (t,x)) (𝓝 0))
    simpa only [Real.norm_eq_abs,h.translate ha,add_zero] using
      (h.translation z.2).distance (h.translation x) ha z.1 0
  simpa only [ContinuousAt,uncurry,sub_add_cancel,zero_add] using! he.add ht

def traceField (b : ℝ) (F : ℝ → ℝ → ℝ) (r : ℝ) := P (r-b) (F r)

lemma trace_field (hf : SPDE.Field F) (hc : Continuous (uncurry F)) (b : ℝ) :
    SPDE.Field (traceField b F) := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  have hj : Continuous (uncurry (traceField b F)) := by
    refine continuous_of_dominated
      (F := fun z : ℝ × ℝ => fun y => F z.1 (z.2 + √(z.1-b) * y)) (bound := fun _ => B)
      (fun z => ((hf.bb z.1).integral _ _).aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _ _)
      (integrable_const _) (ae_of_all _ fun y => hc.comp
        (show Continuous (fun z : ℝ × ℝ => (z.1,z.2 + √(z.1-b) * y)) by fun_prop))
  exact ⟨hj.measurable,fun _ => hj.comp (continuous_const.prodMk continuous_id'),
    fun _ => hj.comp (continuous_id'.prodMk continuous_const),B,hB,
    fun r x => P_bound (hb r) _ _⟩

lemma ctrace (hf : SPDE.Field F) (hc : Continuous (uncurry F)) (μ b) :
    Continuous (trace μ b F) := by
  have h := trace_field hf hc b
  obtain ⟨B,_,hb⟩ := h.bound
  exact continuous_of_dominated (F := traceField b F) (bound := fun _ => B)
    (fun r => (h.bb r).meas.aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _ _)
    (integrable_const _) (ae_of_all _ h.time)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.joint
#print axioms StableHeat.Cut.Laplace.ctrace

