import StableHeat.Paper.Interval
import StableHeat.Stop.Solution

/-! Predictability and support of the stopped integrand. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}


lemma predictable_stop (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) :
    MeasurableSet[predict ℱ] {q : Ω × Mark | q.2.1 ≤ σ q.1} := by
  let _ := predict ℱ
  have he : {q : Ω × Mark | q.2.1 ≤ σ q.1} =
      (⋃ b : ℚ, {q : Ω × Mark | (b : ℝ) < q.2.1 ∧ σ q.1 ≤ b})ᶜ := by
    ext q
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion]
    constructor
    · rintro hh ⟨b,hb,hb'⟩
      exact hb.not_ge (hh.trans hb')
    · intro hh
      by_contra! ht
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ht
      exact hh ⟨b,hb',hb.le⟩
  rw [he]
  exact (MeasurableSet.iUnion fun b : ℚ =>
    MeasurableSpace.measurableSet_generateFrom (time_gate (stop_le hσ b))).compl

lemma field_known (s t a : ℝ) (hu : Predictable ℱ u) (hf : Measurable f) :
    Known ℱ (source a u f s t) := by
  let _ := predict ℱ
  have hp := predict_mark ℱ
  exact Measurable.ite (hp.fst measurableSet_Ioc) (((hf.comp hp.snd.fst).mul
    ((predict_field hu).pow measurable_const)).mul hp.snd.snd) measurable_const

omit m in
lemma stopped_mask (a s t : ℝ) (u : Density Ω) (f : ℝ → ℝ) (σ : Ω → ℝ) (w : Ω) (p : Mark) :
    integrand a u f σ s t w p = if p.1 ≤ σ w then source a u f s t w p else 0 := by
  unfold integrand source shape panel Dynkin.root
  simp only [mem_Ioc]
  split_ifs <;> grind

lemma stopped_known (s t a : ℝ) (hu : Predictable ℱ u) (hf : Measurable f)
    (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) :
    Known ℱ (integrand a u f σ s t) := by
  let _ := predict ℱ
  change Measurable (uncurry _)
  have hm : Measurable (uncurry (source a u f s t)) := field_known s t a hu hf
  classical
  convert Measurable.ite (predictable_stop hσ) hm (measurable_const (a := (0:ℝ))) using 1
  · ext q
    simp only [uncurry,stopped_mask]
  · exact Classical.decPred _

omit m in
lemma stopped_time (a s t : ℝ) (u : Density Ω) (f : ℝ → ℝ) (σ : Ω → ℝ) (w : Ω) (p : Mark)
    (h : p.1 ∉ Ioc s t) : integrand a u f σ s t w p = 0 := by
  simp [stopped_mask,source,shape,h]

lemma stopped_pos (a s t : ℝ) (hu : ∀ t w x, 0 ≤ u t w x) (hf : ∀ x, 0 ≤ f x)
    (σ : Ω → ℝ) : ∀ᵐ q ∂P.prod (intensity a), 0 ≤ integrand a u f σ s t q.1 q.2 := by
  have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with q hq
  unfold integrand
  split
  · exact mul_nonneg (mul_nonneg (hf _) (rpow_nonneg (hu _ _ _) _)) (le_of_lt hq)
  · exact le_rfl

end StableHeat.Paper

