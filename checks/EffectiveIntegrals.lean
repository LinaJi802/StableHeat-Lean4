import StableHeat.Cut.Effective

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE.Dynkin Levy

/-- Both half-line integrals of (3.2) as finite real integrals.
The proof includes zero density. -/
theorem effective_integrals {a d u : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : 0 ≤ u) :
    let I := {z | 0 < J a d u z}.indicator (fun _ => (1:ℝ))
    IntegrableOn I (Ioi 0) (nu a) ∧ IntegrableOn (J a d u) (Ioi 0) (nu a) ∧
    (∫ z in Ioi 0, I z ∂nu a) = cAlpha a / a * d^(-a) * u ∧
    (∫ z in Ioi 0, J a d u z ∂nu a) = cAlpha a * d^(1-a)/(a*(a-1)) * u := by
  let E := {z | 0 < J a d u z}
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    (show Measurable (J a d u) by unfold J; fun_prop)
  have he : nu a E = ENNReal.ofReal (count a d * u) := effective ha hd hu
  have hf : nu a E < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
  have hp : (nu a).restrict (Ioi 0) = nu a := Measure.restrict_eq_self_of_ae_mem (ae_pos a)
  obtain ⟨hi,hj⟩ := mean_real ha hd hu
  dsimp only [IntegrableOn]
  rw [hp]
  refine ⟨(integrable_indicator_iff hm).mpr (integrableOn_const hf.ne),hi,?_,hj⟩
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
    he,ENNReal.toReal_ofReal (mul_nonneg (count_pos ha hd).le hu),count]
  ring

end StableHeat.Cut

#print axioms StableHeat.Cut.effective_integrals

