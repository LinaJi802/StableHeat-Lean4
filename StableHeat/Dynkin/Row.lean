import StableHeat.Dynkin.Secant

/-! A uniform collection of bounds for a moving test and the terms in
its backward heat operator. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {r s t T B C : ℝ} {f g d e : Surface}

structure Row (T B : ℝ) (f d : Surface) : Prop extends Curve T f d where
  nonnegative : 0 ≤ B
  first : ∀ r ∈ Icc 0 T, Plus B (f r)
  second : ∀ r ∈ Icc 0 T, Bounded B (d r)
  half : ∀ r ∈ Icc 0 T, Bounded B (halfLap (f r))

lemma row (h : Curve T f d) : ∃ B, Row T B f d := by
  obtain ⟨A,ha,hA⟩ := h.base.bound
  obtain ⟨C,hc,hC⟩ := h.time.bound
  obtain ⟨D,hd,hD⟩ := h.space.bound
  refine ⟨A+C+D,h,by positivity,fun r hr =>
    ⟨⟨(h.base.space _ hr).measurable,fun y => (hA _ hr y).trans (by linarith)⟩,h.nonneg _ hr⟩,
    fun r hr => ⟨(h.time.space _ hr).measurable,fun y => (hC _ hr y).trans (by linarith)⟩,
    fun r hr => ⟨measurable_const.mul (h.space.space _ hr).measurable,fun y => ?_⟩⟩
  rw [halfLap,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
    ((hD _ hr y).trans (by linarith))

lemma Row.mono (h : Row T B f d) (hb : B ≤ C) : Row T C f d :=
  ⟨h.toCurve,h.nonnegative.trans hb,fun r hr => (h.first r hr).mono hb,
    fun r hr => (h.second r hr).mono hb,fun r hr => (h.half r hr).mono hb⟩

lemma Row.approx {z : ℕ → ℝ} (h : Row T B f d) (hr : r ∈ Icc 0 T)
    (hz : ∀ n, z n ∈ Icc 0 T) (hl : Tendsto z atTop (𝓝 r)) :
    Positive B (fun n => f (z n)) (f r) ∧
    Approx B (fun n => halfLap (f (z n))) (halfLap (f r)) := by
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hz⟩
  exact ⟨⟨⟨fun n => (h.first _ (hz n)).toBounded,fun y =>
    ((h.base.time y) r hr).tendsto.comp ht⟩,fun n => h.nonneg _ (hz n)⟩,
    ⟨fun n => h.half _ (hz n),fun y =>
      (((h.space.time y) r hr).tendsto.comp ht).const_mul _⟩⟩

def heatOp (f d : Surface) : Surface := fun r y => d r y + halfLap (f r) y

lemma Row.source (h : Row T B f d) (hr : r ∈ Icc 0 T) :
    Bounded (B+B) (heatOp f d r) :=
  ⟨(h.second _ hr).meas.add (h.half _ hr).meas,fun y =>
    (abs_add_le _ _).trans (add_le_add ((h.second _ hr).norm y) ((h.half _ hr).norm y))⟩

lemma source_pair {φ : ℝ → ℝ} (h : Row T B f d) (hr : r ∈ Icc 0 T) (hf : Slice φ) :
    pair φ (heatOp f d r) = pair φ (d r) + pair φ (halfLap (f r)) := by
  simp only [heatOp,pair,mul_add]
  rw [integral_add (hf.integral (h.second _ hr).bb) (hf.integral (h.half _ hr).bb)]

lemma sumEval_bound (h : Row T B f d) (k : Row T B g e)
    (hr : r ∈ Icc 0 T) (Q R : State) :
    |sumEval d e r Q R| ≤ B*(mass Q + mass R) := by
  rw [sumEval,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (bound_eval Q (h.second _ hr).norm)
    (bound_eval R (k.second _ hr).norm))

end StableHeat.SPDE.Dynkin
