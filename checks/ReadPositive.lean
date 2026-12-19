import checks.UnitMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {I : Type*} [i : MeasurableSpace I] {Λ : Measure I}
  {U V : I → ℝ → ℝ} {F G : I → ℝ}

def ReadOn (Λ : Measure I) (U : I → ℝ → ℝ) :=
  ∃ W : I → ℝ → ℝ, Measurable (Function.uncurry W) ∧
    ∀ᵐ p ∂Λ, ∀ t ≥ 0, W p t = U p t

lemma ReadOn.eval (hu : ReadOn Λ U) (hf : AEMeasurable F Λ) (hF : ∀ᵐ p ∂Λ, 0 ≤ F p) :
    AEMeasurable (fun p => U p (F p)) Λ := by
  obtain ⟨W,hm,he⟩ := hu
  apply (hm.comp_aemeasurable (aemeasurable_id.prodMk hf)).congr
  filter_upwards [he,hF] with p h h'
  exact h _ h'

lemma ReadOn.integral (hu : ReadOn Λ U) (hf : AEMeasurable F Λ) (hs : 0 ≤ s) :
    AEMeasurable (fun p => ∫ r in Ioc s (F p), U p r) Λ := by
  obtain ⟨W,hm,he⟩ := hu
  refine (measurable_interval (F := W) hm (measurable_const (a := s))
    hf.measurable_mk).aemeasurable.congr ?_
  filter_upwards [he,hf.ae_eq_mk] with p h h'
  rw [h']
  exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => h _ (hs.trans hr.1.le))

lemma ReadOn.fluct (hu : ReadOn Λ U) (hv : ReadOn Λ V) (hf : AEMeasurable F Λ)
    (hs : 0 ≤ s) :
    AEMeasurable (fun p => fluctuation s (F p) (U p) (V p)) Λ :=
  ((hu.eval ((aemeasurable_const (b := s)).max hf)
    (ae_of_all _ fun _ => hs.trans (le_max_left _ _))).sub
      (hu.eval aemeasurable_const (ae_of_all _ fun _ => hs))).sub (hv.integral hf hs)

lemma ReadOn.cut [IsFiniteMeasure Λ] (hu : ReadOn Λ U) (hf : AEMeasurable F Λ) (n : ℕ) :
    AEMeasurable (fun p => cutTime (F p) (U p) n) Λ := by
  obtain ⟨W,hm,he⟩ := hu
  let A := {q : I × ℝ | q.2 = hf.mk F q.1 ∨ 0 ≤ q.2 ∧ (n:ℝ) < W q.1 q.2}
  have ha : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd (hf.measurable_mk.comp measurable_fst)).union
      ((measurableSet_le (measurable_const (a := (0:ℝ))) measurable_snd).inter (measurableSet_lt (measurable_const (a := (n:ℝ))) hm))
  refine debut ha ?_
  filter_upwards [he,hf.ae_eq_mk] with p hp hh r
  change firstMass (F p) (n:ℝ) (U p) < r ↔ _
  rw [exit_iff,hh]
  refine exists_congr fun t => and_congr_right fun _ => or_congr Iff.rfl ?_
  exact and_congr_right fun ht => by simp [hp t ht]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.eval
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.integral
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.fluct
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadOn.cut

