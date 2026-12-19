import StableHeat.Ito.Sum
import StableHeat.Jet.Functions

/-!
# Joint change of variables at the level of expectations

For a finite set of coordinates, the exponential formula implies the
generator identity for the entire algebra of controlled tests.
-/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec dot)
variable {ι Ω : Type*} [Fintype ι] [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Poisson.Noise a P ℱ}
  {f g d e : ι → Surface} {u v : Density Ω} {X Y : Path Ω} {μ η : State} {l : Vec ι}

lemma expon_end {H : ℝ} (hx : Segment N μ X u H) (hy : Segment N η Y v H)
    (hf : Family f d) (hg : Family g e) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    Integrable (fun ω => (Jet.expon l).val (endpoint f g X Y t ω)) P := by
  have hm := (dot_meas l).comp (endpoint_meas hf.base hg.base
    ((hx.adapted t ht).mono (ℱ.le _) le_rfl) ((hy.adapted t ht).mono (ℱ.le _) le_rfl))
  refine .of_bound hm.neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  simp only [Jet.expon,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (Jet.dot_nn hl (endpoint_nn hf hg _ _ _ _))

lemma expon_drift (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    Integrable (fun w => (Jet.expon l).dir (observe f g u v w) (observe d e u v w))
      (clock P s t) := by
  obtain ⟨C,hc⟩ := Jet.expon_bound hl
  have hm := (dot_meas l).comp (observe_meas hf.base hg.base hx.predictable hy.predictable)
  have hn := (dot_meas l).comp (observe_meas hf.term hg.term hx.predictable hy.predictable)
  refine ((obs_integrable hx hy hf.term hg.term hs).const_mul C).mono'
    (hm.neg.exp.mul hn).neg.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact hc.dir _ (observe_nn hf hg hx.nonneg hy.nonneg w) _

lemma expon_jump (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s)
    (hl : 0 ≤ l) :
    Integrable (fun z => (Jet.expon l).rem (observe f g u v z.1) (jump a f g u v z))
      (marks P a s t) := by
  obtain ⟨C,hc⟩ := Jet.expon_bound hl
  have hm := (dot_meas l).comp (observe_meas hf.base hg.base hx.predictable hy.predictable)
  have hn := (dot_meas l).comp (jump_meas a hf.base hg.base hx.predictable hy.predictable)
  have hk : Measurable (fun z => (Jet.expon l).rem (observe f g u v z.1) (jump a f g u v z)) := by
    simp only [Jet.expon_rem]
    exact (hm.neg.exp.comp measurable_fst).mul
      ((show Continuous Poisson.κ by unfold Poisson.κ; fun_prop).measurable.comp hn)
  refine ((jump_integrable hx hy ha hf hg hs).const_mul C).mono' hk.aestronglyMeasurable ?_
  filter_upwards [marks_pos P a s t] with p hz
  rw [Real.norm_eq_abs]
  exact hc.rem _ (observe_nn hf hg hx.nonneg hy.nonneg p.1) _
    (jump_nn hf hg hx.nonneg hy.nonneg a hz.le)

lemma exponential (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (he : Identity P X Y u v a s t
      (combo l f) (combo l g) (combo l d) (combo l e)) :
    (sample P a s t f g d e X Y u v).Law (Jet.expon l) := by
  have hi := expon_drift hx hy hf hg hs hl
  have hj := expon_jump hx hy ha hf hg hs hl
  refine ⟨expon_end (P := P) hx hy hf hg hs hl,expon_end (P := P) hx hy hf hg ht hl,hi,hj,?_⟩
  simp only [sample,dot_endpoint_obs l hf.base hg.base,marks]
  rw [integral_prod _ hj,← integral_add hi hj.integral_prod_left]
  refine (Increment.value he).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hj.prod_right_ae,hx.slices hs,hy.slices hs] with w hw hu hv
  exact (exponential_marks hl ha hf hg w.2 hu.slice hv.slice hw).symm

theorem calculus (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (he : ∀ l, 0 ≤ l → Identity P X Y u v a s t
      (combo l f) (combo l g) (combo l d) (combo l e)) {F : Jet.Test ι}
    (hF : Jet.Generated F) : (sample P a s t f g d e X Y u v).Law F :=
  Jet.Sample.functional (valid_segment hx hy ha hf hg hs)
    (fun _ hl => exponential hx hy ha hf hg hs ht hl (he _ hl)) hF

end StableHeat.SPDE.Ito
