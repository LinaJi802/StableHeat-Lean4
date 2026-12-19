import checks.WindowReading

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint

def look (t : ℝ) (n : ℕ) := min (max (Round.q n) 0) t
def classify (j : ℕ) (p : Mark) := Round.idx j p.1
def binSet (D : Set Mark) (j n : ℕ) := D ∩ classify j ⁻¹' {n}

lemma look_range (ht : 0 ≤ t) (n) : look t n ∈ Icc (0:ℝ) t :=
  ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩

lemma bin_box (hD : Box a 0 t D₀) (j n) : Box a 0 (look t n) (binSet D₀ j n) := by
  have hm : Measurable (classify j) := (Round.midx j).comp measurable_fst
  refine ⟨hD.measurable.inter (hm (measurableSet_singleton n)),
    (measure_mono inter_subset_left).trans_lt hD.finite,?_⟩
  rintro p ⟨hp,hq⟩
  have hc : Round.idx j p.1 = n := hq
  rw [← hc]
  exact ⟨(hD.time p hp).1,le_min ((Round.spec j p.1).1.le.trans (le_max_left _ _))
    (hD.time p hp).2⟩

/-- A bounded change of measure on past events. No condition on how the
likelihood behaves after the specified terminal time is used. -/
structure PastLaw (Q Q' : Measure Ω) (ℱ : Filtration ℝ m) (t : ℝ)
    (Z : ℝ → Ω → ℝ≥0∞) : Prop where
  time : 0 ≤ t
  ac : Q' ≪ Q
  sections : ∀ s ∈ Icc (0:ℝ) t, AEMeasurable (Z s) Q
  past : ∀ s ∈ Icc (0:ℝ) t, ∀ A, MeasurableSet[ℱ s] A → Q' A = ∫⁻ w in A, Z s w ∂Q
  bound : ∃ C < (∞ : ℝ≥0∞), ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) t, Z s w ≤ C
  right : ∀ᵐ w ∂Q, ∀ s ∈ Ioc (0:ℝ) t,
    Tendsto (fun j => Z (look t (Round.idx j s)) w) atTop (𝓝 (Z s w))

lemma PastLaw.test (Lw : PastLaw Q Q' ℱ t Z) (hs : s ∈ Icc (0:ℝ) t)
    {V : Ω → ℝ≥0∞} (hV : Measurable[ℱ s] V) :
    (∫⁻ w, V w ∂Q') = ∫⁻ w, Z s w * V w ∂Q := by
  have he : Q'.trim (ℱ.le s) = (Q.withDensity (Z s)).trim (ℱ.le s) := by
    apply @Measure.ext Ω (ℱ s)
    intro A hA
    rw [trim_measurableSet_eq (ℱ.le s) hA,trim_measurableSet_eq (ℱ.le s) hA,
      withDensity_apply _ (ℱ.le s _ hA),Lw.past _ hs _ hA]
  rw [← lintegral_trim (ℱ.le s) hV,he,lintegral_trim _ hV]
  exact lintegral_withDensity_eq_lintegral_mul₀ (Lw.sections _ hs) (hV.mono (ℱ.le s) le_rfl).aemeasurable

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bin_box
#print axioms StableHeat.Growth.Sampling.PastLaw.test

