import checks.MarkClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}

namespace MarkReal
variable {c : ℝ}

lemma pred_meas (h : MarkReal ℱ G) : Measurable[predict ℱ] G := by
  let _ := predict ℱ
  let _ := pred ℱ
  unfold MarkReal at h
  exact h.comp ((predict_time ℱ).prodMk (predict_mark ℱ).snd)

lemma meas (h : MarkReal ℱ G) : Measurable G :=
  h.pred_meas.mono (predict_le ℱ) le_rfl

lemma ofReal (h : MarkReal ℱ G) : MarkTest ℱ fun q => ENNReal.ofReal (G q) := by
  let _ := pred ℱ
  exact Measurable.ennreal_ofReal h

lemma pair (hg : MarkReal ℱ G) (hh : MarkReal ℱ H) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : MarkReal ℱ fun q => f (G q) (H q) := by
  let _ := pred ℱ
  exact hf.comp (Measurable.prodMk hg hh)

lemma unary (h : MarkReal ℱ G) (hf : Measurable f) : MarkReal ℱ fun q => f (G q) := by
  let _ := pred ℱ
  exact hf.comp h

lemma mul (hg : MarkReal ℱ G) (hh : MarkReal ℱ H) : MarkReal ℱ fun q => G q * H q := by
  let _ := pred ℱ
  exact Measurable.mul hg hh

lemma add (hg : MarkReal ℱ G) (hh : MarkReal ℱ H) : MarkReal ℱ fun q => G q + H q := by
  let _ := pred ℱ
  exact Measurable.add hg hh

lemma sub (hg : MarkReal ℱ G) (hh : MarkReal ℱ H) : MarkReal ℱ fun q => G q - H q := by
  let _ := pred ℱ
  exact Measurable.sub hg hh

lemma const (ℱ : Filtration ℝ m) (c : ℝ) : MarkReal ℱ fun _ => c := measurable_const

lemma from_past {Y : ℝ × Ω → ℝ} (hy : Measurable[pred ℱ] Y) :
    MarkReal ℱ (fun q => Y (q.2.1,q.1)) := by
  let _ := pred ℱ
  exact hy.comp measurable_fst

lemma gate (hw : Measurable[ℱ s] W) :
    MarkReal ℱ (fun q => if s < q.2.1 then W q.1 else 0) := by
  classical
  apply from_past (Y := fun q => if s < q.1 then W q.2 else 0)
  intro A hA
  have hh : MeasurableSet[pred ℱ] (Ioi s ×ˢ (W ⁻¹' A)) :=
    MeasurableSpace.measurableSet_generateFrom ⟨s,W ⁻¹' A,hw hA,rfl⟩
  have hm : MeasurableSet[pred ℱ] {q : ℝ × Ω | s < q.1} := past_time ℱ measurableSet_Ioi
  by_cases h : 0 ∈ A
  · convert hh.union hm.compl using 1
    ext q
    by_cases he : s < q.1 <;> simp [he,h]
  · convert hh using 1
    ext q
    by_cases he : s < q.1 <;> simp [he,h]

end MarkReal

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.MarkReal.meas
#print axioms StableHeat.Growth.Sampling.MarkReal.gate

