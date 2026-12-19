import StableHeat.Ito.Array

/-! Integrability of the vectors of drifts and jumps, jointly over the
clock and the mark space. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec)
variable {ι Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Poisson.Noise a P ℱ}
  {f g d e : ι → Surface} {u v : Density Ω} {X Y : Path Ω} {μ η : State}

omit [IsProbabilityMeasure P] in
lemma marks_pos (P : Measure Ω) (a s t : ℝ) : ∀ᵐ p ∂marks P a s t, 0 < p.2.2 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a))

omit m in
lemma jump_nn (hf : Family f d) (hg : Family g e)
    (hu : ∀ r ω y, 0 ≤ u r ω y) (hv : ∀ r ω y, 0 ≤ v r ω y)
    (a : ℝ) {p : Point Ω} (hz : 0 ≤ p.2.2) : 0 ≤ jump a f g u v p := by
  intro i
  exact mul_nonneg (add_nonneg
    (mul_nonneg (hf.nn i _ _) (root_nonneg _ (hu _ _ _)))
    (mul_nonneg (hg.nn i _ _) (root_nonneg _ (hv _ _ _)))) hz

variable [Fintype ι]

lemma obs_integrable (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (hf : ∀ i, Field (f i)) (hg : ∀ i, Field (g i)) (hs : 0 ≤ s) :
    Integrable (fun w => ‖observe f g u v w‖) (clock P s t) := by
  obtain ⟨B,hb,h₁,h₂⟩ := simultaneous hf hg
  refine ((totals_int_segment hx hy hs).const_mul B).mono'
    (observe_meas hf hg hx.predictable hy.predictable).norm.aestronglyMeasurable ?_
  filter_upwards [hx.slices hs, hy.slices hs] with w hu hv
  rw [norm_norm]
  have hh : 0 ≤ B*totals u v w := mul_nonneg hb (add_nonneg hu.slice.pos hv.slice.pos)
  refine (pi_norm_le_iff_of_nonneg hh).mpr fun i => ?_
  rw [Real.norm_eq_abs,totals,mul_add]
  exact Jet.abs_sum (hu.slice.bound (h₁ i _).bb (h₁ _ _).norm)
    (hv.slice.bound (h₂ i _).bb (h₂ _ _).norm)

lemma jump_integrable (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s) :
    Integrable (fun p => Jet.cost ‖jump a f g u v p‖) (marks P a s t) := by
  obtain ⟨B,hb,h₁,h₂⟩ := simultaneous hf.base hg.base
  have hm := (jump_meas a hf.base hg.base hx.predictable hy.predictable).norm
  refine ((envelope_int hx hy ha hb hs).const_mul 16).mono'
    (((measurable_const.min hm).mul hm).aestronglyMeasurable) ?_
  filter_upwards [marks_pos P a s t] with p hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Jet.cost_nn (norm_nonneg _))]
  refine (cost_κ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Poisson.κ_mono (norm_nonneg _) ?_) (by norm_num))
  have hu := root_nonneg a (hx.nonneg p.1.2 p.1.1 p.2.1)
  have hv := root_nonneg a (hy.nonneg p.1.2 p.1.1 p.2.1)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg
    (mul_nonneg hb hu) (mul_nonneg hb hv)) hz.le)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (jump_nn hf hg hx.nonneg hy.nonneg a hz.le i)]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((h₁ i _).norm _)) hu)
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((h₂ i _).norm _)) hv)) hz.le

lemma valid_segment (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s) :
    (sample P a s t f g d e X Y u v).Valid := by
  refine ⟨by change IsFiniteMeasure P; infer_instance,
    ae_of_all _ fun _ => endpoint_nn hf hg _ _ _ _,
    ae_of_all _ fun _ => endpoint_nn hf hg _ _ _ _,
    ae_of_all _ fun _ => observe_nn hf hg hx.nonneg hy.nonneg _,
    ae_of_all _ fun _ => observe_nn hf hg hx.nonneg hy.nonneg _,?_,
    obs_integrable hx hy hf.term hg.term hs,jump_integrable hx hy ha hf hg hs⟩
  filter_upwards [marks_pos P a s t] with p hp
  exact jump_nn hf hg hx.nonneg hy.nonneg a hp.le

lemma valid (hx : Solution N μ X u) (hy : Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s) (t) :
    (sample P a s t f g d e X Y u v).Valid :=
  valid_segment (hx.segment t) (hy.segment t) ha hf hg hs

end StableHeat.SPDE.Ito
