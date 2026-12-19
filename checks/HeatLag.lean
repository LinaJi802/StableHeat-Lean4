import checks.HorizonDown

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace HeatPair
variable [IsProbabilityMeasure Q] {F : ℝ → ℝ≥0∞}
variable (B : HeatPair P ℱ Q X Y m₀)
include B

omit [IsProbabilityMeasure P] in
lemma conditional_lag (r : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hf : BB f)
    (he : ∀ A, MeasurableSet[ℱ s] A → (∫ w in A, difference (X t w) (Y t w) f ∂P) =
      ∫ w in A, difference (X s w) (Y s w) (Heat.P r f) ∂P) :
    Q[normalizedTest X Y f t | ℱ s] =ᵐ[Q] normalizedTest X Y (Heat.P r f) s := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (B.integrable ht' hf) (fun _ _ _ => (B.integrable hs' (hf.propagate _)).integrableOn)
    ?_ (B.read hs' (hf.propagate _)).aestronglyMeasurable).symm
  intro A hA _
  rw [B.change_measure hs' (hf.propagate _) hA,
    B.change_measure ht' hf (ℱ.mono hst _ hA),he A hA]


omit [IsProbabilityMeasure P] in
lemma positive_identity_lag (r : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hF : Measurable F)
    (he : ∀ f, Data f → ∀ A, MeasurableSet[ℱ s] A →
      (∫ w in A, difference (X t w) (Y t w) f ∂P) =
        ∫ w in A, difference (X s w) (Y s w) (Heat.P r f) ∂P) :
    Q⁻[normalizedPositive X Y F t | ℱ s] =ᵐ[Q] normalizedPositive X Y (positiveHeat r F) s := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  obtain ⟨V,hV⟩ := ascends hF
  have hw := hV.heat r
  refine (condLExp_congr_ae (B.represent ht' hV)).trans (EventuallyEq.trans ?_
    (B.represent hs' hw).symm)
  refine (ae_eq_condLExp (ℱ.le _) Q _
    (Measurable.iSup fun n => (B.read hs' (hw.data n).toBB).ennreal_ofReal) ?_).symm
  intro A hA
  rw [B.set_sup hs' hw A,B.set_sup ht' hV A]
  refine iSup_congr fun n => ?_
  rw [B.change_measure hs' (hw.data n).toBB hA,
    B.change_measure ht' (hV.data n).toBB (ℱ.mono hst _ hA),he _ (hV.data n) A hA]

end HeatPair

end StableHeat.Growth

#print axioms StableHeat.Growth.HeatPair.conditional_lag
#print axioms StableHeat.Growth.HeatPair.positive_identity_lag

