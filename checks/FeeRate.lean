import checks.ConditionalWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {R R' : Ω × ℝ → ℝ} {Φ Ψ : Ω → ℝ}

def panel (D : Fee Ω) (q : Ω × ℝ) (y : ℝ × ℝ) := D (q.1,q.2,y)
def pace (a : ℝ) (D : Fee Ω) (q : Ω × ℝ) := ∫ y, panel D q y ∂marks a

lemma roll_fubini (Q : Measure Ω) (a s t : ℝ) (D : Fee Ω) :
    Integrable (Function.uncurry (panel D)) ((clock Q s t).prod (marks a)) ↔
      Integrable D (roll Q a s t) :=
  (measurePreserving_prodAssoc Q (volume.restrict (Ioc s t)) (marks a)).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding

lemma pace_fubini [SFinite Q] (h : Integrable D (roll Q a s t)) :
    (∀ᵐ q ∂clock Q s t, Integrable (panel D q) (marks a)) ∧
      Integrable (pace a D) (clock Q s t) ∧
      (∫ q, D q ∂roll Q a s t) = ∫ q, pace a D q ∂clock Q s t := by
  have : SFinite (clock Q s t) := by unfold clock; infer_instance
  have hi := (roll_fubini Q a s t D).mpr h
  refine ⟨hi.prod_right_ae,hi.integral_prod_left,?_⟩
  exact ((measurePreserving_prodAssoc Q (volume.restrict (Ioc s t)) (marks a)).integral_comp'
    D).symm.trans (integral_prod _ hi)

lemma clock_le (Q : Measure Ω) [SFinite Q] (hs : 0 ≤ s) (ht : t ≤ T)
    (A : Set Ω) : clock (Q.restrict A) s t ≤ clock Q 0 T := by
  unfold clock
  rw [Measure.restrict_prod_eq_prod_univ]
  refine Measure.restrict_le_self.trans ?_
  have hev := Measure.prod_restrict (μ := Q) (ν := volume.restrict (Ioc (0:ℝ) T)) univ (Ioc s t)
  rw [Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioc,
     inter_eq_left.mpr (Ioc_subset_Ioc hs ht)] at hev
  rw [hev]
  exact Measure.restrict_le_self

lemma Mean.of_rates [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (hi : Integrable D (roll Q a 0 T))
    (hp : pace a D =ᵐ[clock Q 0 T] R)
    (he : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
      Dynkin.Increment (Q.restrict A) s t R
        ((∫ w in A, X t w ∂Q) - ∫ w in A, X s w ∂Q)) :
    Mean Q ℱ a T X D := by
  refine Mean.of_events hx hi (fun s t hs hst ht A hA => ?_)
  have hj : Integrable D (roll (Q.restrict A) a s t) := by
    rw [roll,Measure.restrict_prod_eq_prod_univ]
    exact (hi.mono_measure (roll_le Q a hs ht)).integrableOn
  rw [show (fun w => move X w s t) = fun w => X t w - X s w from rfl,
    integral_sub (hx.weight ⟨hs.trans hst,ht⟩).int.integrableOn
      (hx.weight ⟨hs,hst.trans ht⟩).int.integrableOn,
    (pace_fubini hj).2.2,← (he s t hs hst ht A hA).value]
  exact integral_congr_ae (ae_mono (clock_le Q hs ht A) hp.symm)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.roll_fubini
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_fubini
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.of_rates

