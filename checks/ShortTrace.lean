import checks.LocalRate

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

lemma Trace.short (hx : Trace Q ℱ T X X₀) (ht : t ≤ T) : Trace Q ℱ t X X₀ := by
  obtain ⟨B,hb⟩ := hx.bound
  have hi : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  refine ⟨⟨B,?_⟩,fun s hs => hx.read _ (hi hs),hx.past,?_,?_⟩
  · filter_upwards [hb] with w hh s hs
    exact hh _ (hi hs)
  · filter_upwards [hx.right] with w hh s hs
    exact (hh _ (hi hs)).mono_left (nhdsWithin_mono _ (Icc_subset_Icc_right ht))
  filter_upwards [hx.left] with w hh s hs
  exact hh _ (Ioc_subset_Ioc_right ht hs)

lemma Mean.short [SFinite Q] (hx : Mean Q ℱ a T X D) (ht : t ≤ T) :
    Mean Q ℱ a t X D :=
  ⟨hx.on_span le_rfl ht,fun _ _ hs hr hr' => hx.law _ _ hs hr (hr'.trans ht)⟩

lemma Process.short [SFinite Q] (hx : Process Q N T ρ X X₀ D J) (ht : t ≤ T) :
    Process Q N t ρ X X₀ D J := by
  refine ⟨hx.trace.short ht,⟨hx.points.mark,?_⟩,hx.mean.short ht,
    hx.energy.mono_measure (roll_le Q a le_rfl ht),hx.square.short ht⟩
  filter_upwards [hx.points.jumps] with w hw p hp
  exact hw p (Ioc_subset_Ioc_right ht hp)

lemma Balance.short (C₀ : Balance N Q T ρ) (ht : t ∈ Icc (0:ℝ) T) :
    Balance N Q t ρ := by
  have hb : ∀ D, Box a 0 t D → Box a 0 T D := fun _ h =>
    ⟨h.measurable,h.finite,fun _ hp => Ioc_subset_Ioc_right ht.2 (h.time _ hp)⟩
  exact ⟨ht.1,C₀.ac,C₀.meas,fun D h => C₀.finite _ (hb D h),
    fun D h => C₀.swap _ (hb D h)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.short
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.short
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.short
#print axioms StableHeat.Growth.Sampling.Quadratic.Balance.short

