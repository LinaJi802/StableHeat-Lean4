import checks.ReadGate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {I : Type*} [i : MeasurableSpace I] {Λ : Measure I}
  {U V : I → ℝ → ℝ} {F G : I → ℝ}
variable {J W : I → ℝ → ℝ} {b l L M : ℝ} {event : I → Prop}
open Classical

lemma ReadOn.debit (h : ReadOn Λ J) (hs : 0 ≤ s) :
    ReadOn Λ (fun p => Sampling.debit s (J p)) := by
  obtain ⟨Y,hm,he⟩ := h
  refine ⟨fun p => Sampling.debit s (Y p),?_,?_⟩
  · exact measurable_interval (F := fun q : I × ℝ => consume (Y q.1))
      (measurable_const.add (hm.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))) (measurable_const (a := s)) measurable_snd
  filter_upwards [he] with p h t _
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp only [consume,h x (hs.trans hx.1.le)]

lemma WeightRule.read {Φ Ψ : (ℝ → ℝ) → ℝ → ℝ} (h : WeightRule s u b Φ Ψ)
    (hj : ReadOn Λ J) (hs : 0 ≤ s) : ReadOn Λ (fun p => Ψ (J p)) := by
  obtain ⟨A,ha,hA⟩ := h.formula
  obtain ⟨D,hd,he⟩ := hj.debit hs
  obtain ⟨Y,hm,hf⟩ := hj
  refine ⟨fun p t => A (t,D p t,Y p t),ha.comp (measurable_snd.prodMk (hd.prodMk hm)),?_⟩
  filter_upwards [he,hf] with p e f t ht
  rw [hA,e t ht,f t ht]

lemma ReadOn.reduction (h : ReadOn Λ J) (hs : 0 ≤ s) (C) :
    ReadOn Λ (fun p => Sampling.reduction C s (J p)) := by
  obtain ⟨D,hd,he⟩ := h.debit hs
  refine ⟨fun p t => Real.exp (-(C*D p t)),(measurable_const.mul hd).neg.exp,?_⟩
  filter_upwards [he] with p e t ht
  rw [e t ht,Sampling.reduction]

lemma ReadOn.survival (h : ReadOn Λ J) (hs : 0 ≤ s) (a C b u) :
    ReadOn Λ (fun p => weightAt a C b u s (J p)) := by
  obtain ⟨D,hd,he⟩ := h.debit hs
  refine ⟨fun p t => fade a C b u t * max 0 (1-D p t/price a b),
    ((fade_meas a C b u).1.comp measurable_snd).mul
      (measurable_const.max (measurable_const.sub (hd.div_const _))),?_⟩
  filter_upwards [he] with p e t ht
  rw [e t ht,weightAt,chi,room]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.debit
#print axioms StableHeat.Growth.Sampling.Quadratic.WeightRule.read
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.reduction
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.survival

