import checks.NoiseApproximation

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

@[instance_reducible] def largeInformation (r : ℝ) :=
  MeasurableSpace.comap (restrictNoise r) inferInstance

def conditionalLarge (a : ℝ) (Z : World → ℝ) (r : ℝ) :=
  (base a)[Z | largeInformation r]

lemma large_le (r : ℝ) : largeInformation r ≤ inferInstanceAs (MeasurableSpace World) :=
  (mrestrictNoise _).comap_le

lemma large_mono (h : r ≤ t) : largeInformation t ≤ largeInformation r := by
  apply Measurable.comap_le
  let R := fun ν : Measure Mark => ν.restrict (visible t)
  have hr : Measurable R := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [R,Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter (visible_meas _))
  have he : restrictNoise t = R ∘ restrictNoise r := by
    funext w
    exact (Measure.restrict_restrict_of_subset fun _ hp => h.trans hp).symm
  rw [he]
  exact hr.comp (Measurable.of_comap_le le_rfl)

theorem large_factor (a : ℝ) (Z : World → ℝ) (r : ℝ) :
    ∃ f : Measure Mark → ℝ, Measurable f ∧ conditionalLarge a Z r = f ∘ restrictNoise r := by
  have h : Measurable[MeasurableSpace.comap (restrictNoise r) inferInstance]
      (conditionalLarge a Z r) :=
    (show StronglyMeasurable[largeInformation r] (conditionalLarge a Z r)
      from stronglyMeasurable_condExp).measurable
  exact h.exists_eq_measurable_comp

lemma large_meas (a Z r) : Measurable (conditionalLarge a Z r) :=
  (stronglyMeasurable_condExp.mono (large_le r)).measurable

lemma large_known (a Z r) : known r (conditionalLarge a Z r) := by
  obtain ⟨F,_,hF⟩ := large_factor a Z r
  rw [hF]
  exact fun _ _ h => congrArg F h

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.large_le
#print axioms StableHeat.Cut.Concentration.large_mono
#print axioms StableHeat.Cut.Concentration.large_factor
#print axioms StableHeat.Cut.Concentration.large_meas
#print axioms StableHeat.Cut.Concentration.large_known

