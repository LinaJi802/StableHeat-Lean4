import checks.TransitTrace

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

def shock (a : ℝ) (f : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  bg a (f q.2.1) (ξ q.2.1 q.1) q.2.2.1 * q.2.2.2

def expJump (a : ℝ) (X : Path Ω) (f : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  pastValue (previousExp X f) q * (exp (-shock a f ξ q) - 1)

lemma shock_mark (hf : Measurable (Function.uncurry f)) (h : Predictable ℱ ξ) (a) :
    MarkReal ℱ (shock a f ξ) := by
  let _ := pred ℱ
  have hu : MarkReal ℱ (fun q => f q.2.1 q.2.2.1) :=
    hf.comp (((past_time ℱ).comp measurable_fst).prodMk measurable_snd.fst)
  have hv : MarkReal ℱ (fun q => root a (ξ q.2.1 q.1 q.2.2.1)) := field_meas h a
  have hr : MarkReal ℱ (fun q => q.2.2.2) := measurable_snd.snd
  exact (hu.mul hv).mul hr

lemma Transit.changes [IsProbabilityMeasure P] (hf : Transit T f d) (H : Segment N μ X ξ T)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    Changes P N T (currentExp X f) (previousExp X f) (expJump a X f ξ) := by
  have hm := shock_mark hf.meas H.predictable a
  refine ⟨(earlier_exp H ha hf.meas).mark.mul
    ((hm.unary (f := fun x => Real.exp (-x)) measurable_id'.neg.exp).sub
      (MarkReal.const ℱ 1)),?_⟩
  filter_upwards [H.cadlag,segment_at_atom H hT,N.simple_marks] with w hw hj hn p ht hp
  have hu := H.nonneg p.1 w p.2.1
  have hz := ((hn.atom hp).1).2
  simp only [expJump,pastValue,currentExp,previousExp,pre_eq hw ht.1,transform,hj _ ⟨ht.2,hp⟩,
    shock,bg,base,root]
  rw [Cut.place_eval _ _ (mul_nonneg (rpow_nonneg hu (1/a)) hz.le)
    (hf.data (Ioc_subset_Icc_self ht)).toBB,neg_add,exp_add]
  ring_nf

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.shock_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.changes

