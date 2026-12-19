import checks.RecoveredEquation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]
variable {U : ℕ → SPDE.Density Ω} {A : ∀ n : ℕ, Ω → Lone n} {i j : ℕ} {B : ∀ n : ℕ, E → Lone n}

def joined (U : ℕ → SPDE.Density Ω) : SPDE.Density Ω :=
  fun t w x => U ⌈t⌉₊ t w x

def Coherent (P : Measure Ω) (A : ∀ n : ℕ, Ω → Lone n) :=
  ∀ i j : ℕ, i ≤ j → ∀ᵐ w ∂P, ⇑(A i w) =ᵐ[strip i] A j w

omit [IsProbabilityMeasure P] in
lemma joined_pred (hp : ∀ i, SPDE.Predictable ℱ (U i)) : SPDE.Predictable ℱ (joined U) := by
  have ht := Cut.pred_time ℱ
  let _ := SPDE.pred ℱ
  have hm : Measurable (fun z : ℕ × ((ℝ × Ω) × ℝ) =>
      U z.1 z.2.1.1 z.2.1.2 z.2.2) :=
    measurable_from_prod_countable_right fun i => hp i
  have he : Measurable (fun z : (ℝ × Ω) × ℝ => ⌈z.1.1⌉₊) := (ht.comp measurable_fst).nat_ceil
  exact hm.comp (he.prodMk measurable_id')

lemma on_shorter {D : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂strip i, D z) (j : ℕ) :
    ∀ᵐ z ∂strip j, z.1 ≤ (i:ℝ) → D z := by
  rw [← band_measure,ae_restrict_iff' (band_meas _)] at h
  filter_upwards [strip_ae j,ae_mono (strip_le _) h] with z hz hh ht
  exact hh ⟨⟨hz.1.1,ht⟩,trivial⟩

omit [IsProbabilityMeasure P] in
theorem joined_rep (h : Coherent P A) (hu : ∀ i, Represents P (U i) (A i)) (j : ℕ) :
    Represents P (joined U) (A j) := by
  have he (i : ℕ) : ∀ᵐ w ∂P, ∀ᵐ z ∂strip j, i ≤ j → z.1 ≤ (i:ℝ) →
      Joint.panel (U i) w z = A j w z := by
    by_cases hi : i ≤ j
    · filter_upwards [hu i,h i j hi] with w hw hx
      filter_upwards [on_shorter (hw.trans hx) j] with z hz _ ht
      exact hz ht
    simp [hi]
  filter_upwards [ae_all_iff.mpr he] with w hw
  filter_upwards [ae_all_iff.mpr hw,strip_ae j] with z hz ht
  exact hz _ (Nat.ceil_le.mpr ht.1.2) (Nat.le_ceil z.1)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.joined_pred
#print axioms Manuscript.Mesh.on_shorter
#print axioms Manuscript.Mesh.joined_rep

