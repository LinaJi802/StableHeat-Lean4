import checks.BeforeSection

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

def high (L : Track Ω) (s : ℝ) (w : Ω) := ENNReal.ofReal (L s w)

lemma earlier_event [IsFiniteMeasure Q] (Lw : PastLaw Q Q' ℱ T (high L))
    (hl : Trace Q ℱ T L L₀) (hs : s ∈ Ioc 0 T) (hA : A ∈ earlierSets ℱ s) :
    Q' A = ∫⁻ w in A, high L₀ s w ∂Q := by
  obtain ⟨r,hr,hA⟩ := hA
  let τ := fun n => (cell n 0 s s).1
  have he : s ∈ Ioc (0:ℝ) s := ⟨hs.1,le_rfl⟩
  have ht (n) : τ n ∈ Icc (0:ℝ) T :=
    Icc_subset_Icc_right hs.2 (cells n he).1
  have hu : Tendsto τ atTop (𝓝[<] s) := cell_before he
  obtain ⟨B,hB,hZ⟩ := Lw.bound
  have hh : Tendsto (fun n => ∫⁻ w in A, high L (τ n) w ∂Q)
      atTop (𝓝 (∫⁻ w in A, high L₀ s w ∂Q)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => B)
      (fun n => (Lw.sections _ (ht n)).restrict)
      (fun n => ae_restrict_of_ae (hZ.mono fun _ hw => hw _ (ht n))) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top hB.ne (measure_ne_top _ _)
    filter_upwards [ae_restrict_of_ae hl.left] with w hw
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((hw _ hs).comp hu)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh ?_
  filter_upwards [(hu.mono_right nhdsWithin_le_nhds).eventually_const_le hr] with n hn
  exact Lw.past _ (ht n) A (ℱ.mono hn _ hA)

lemma earlier_density [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (Lw : PastLaw Q Q' ℱ T (high L)) (hl : Trace Q ℱ T L L₀) (hs : s ∈ Ioc 0 T) :
    Q'.trim (history_le ℱ s) = (Q.withDensity (high L₀ s)).trim (history_le ℱ s) := by
  have hv (A : Set Ω) (hA : A ∈ earlierSets ℱ s) :
      Q'.trim (history_le ℱ s) A = (Q.withDensity (high L₀ s)).trim (history_le ℱ s) A := by
    have he : MeasurableSet[history ℱ s] A := MeasurableSpace.measurableSet_generateFrom hA
    rw [trim_measurableSet_eq _ he,trim_measurableSet_eq _ he,
      withDensity_apply _ (history_le ℱ s _ he)]
    exact earlier_event Lw hl hs hA
  exact ext_of_generate_finite _ rfl (history_pi ℱ s) hv
    (hv univ ⟨0,hs.1,MeasurableSet.univ⟩)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_event
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_density

