import checks.KnownEvent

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {U : Ω → ℝ} {𝒜 : ℚ → Set Ω}

lemma Known.project [IsFiniteMeasure Q] {D : Set (Ω × ℝ)}
    (hd : MeasurableSet[(ℱ r).prod inferInstance] D)
    (he : ∀ᵐ w ∂Q, (∃ y, (w,y) ∈ D) ↔ w ∈ A) :
    Known Q ℱ r A := by
  let _ := ℱ r
  have h := projection (P := Q.trim (ℱ.le r)) hd
  let S := {w | ∃ y, (w,y) ∈ D}
  have ht : ∀ᵐ w ∂Q, w ∈ toMeasurable (Q.trim (ℱ.le r)) S ↔ w ∈ S :=
    ae_of_ae_trim (ℱ.le r) (h.toMeasurable_ae_eq.mono fun _ hw => hw)
  exact ⟨_,measurableSet_toMeasurable (Q.trim (ℱ.le r)) S,
    (ht.and he).mono fun _ hh => hh.1.trans hh.2⟩

lemma Known.above [IsFiniteMeasure Q] {M : Ω → ℝ → ℝ} {F : Ω × ℝ → ℝ}
    (hm : Measurable[(ℱ r).prod inferInstance] F)
    (he : ∀ᵐ w ∂Q, ∀ v ∈ Ico s t, F (w,v) = M w v) (c : ℝ) :
    Known Q ℱ r {w | ∃ v ∈ Ico s t, c < M w v} := by
  refine Known.project (D := {p : Ω × ℝ | p.2 ∈ Ico s t ∧ c < F p}) ?_ ?_
  · let _ := ℱ r
    exact (measurable_snd measurableSet_Ico).inter (measurableSet_lt measurable_const hm)
  filter_upwards [he] with w hw
  change (∃ v ∈ Ico s t, c < F (w,v)) ↔ ∃ v ∈ Ico s t, c < M w v
  exact exists_congr fun v => and_congr_right fun hv => by rw [hw v hv]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Known.project
#print axioms StableHeat.Growth.Sampling.Quadratic.Known.above

