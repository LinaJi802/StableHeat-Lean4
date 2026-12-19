import checks.CoupledMultiplier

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

def updates (X₀ Y₀ : Track Ω) (J K E : Fee Ω) (ρ : Ω × Mark → ℝ≥0∞) (q : Ω × Mark) :=
  Update (pastValue X₀ q) (pastValue Y₀ q) (J q) (K q) (E q) (ρ q).toReal

lemma measurable_update {ι : Type*} [MeasurableSpace ι] {x y j k w r : ι → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hj : Measurable j) (hk : Measurable k)
    (hw : Measurable w) (hr : Measurable r) :
    MeasurableSet {i | Update (x i) (y i) (j i) (k i) (w i) (r i)} := by
  have h₁ : MeasurableSet {i | 0 ≤ w i} := measurableSet_le measurable_const hw
  have h₂ : MeasurableSet {i | 0 < r i} := measurableSet_lt measurable_const hr
  have h₃ : MeasurableSet {i | x i + j i = x i * r i} :=
    measurableSet_eq_fun (hx.add hj) (hx.mul hr)
  have h₄ : MeasurableSet {i | (y i + k i) * (1+w i) = y i * r i} :=
    measurableSet_eq_fun ((hy.add hk).mul (measurable_const.add hw)) (hy.mul hr)
  have he : {i | Update (x i) (y i) (j i) (k i) (w i) (r i)} =
      {i | 0 ≤ w i} ∩ {i | 0 < r i} ∩ {i | x i + j i = x i * r i} ∩
      {i | (y i + k i) * (1+w i) = y i * r i} := by
    ext i
    exact ⟨fun h => ⟨⟨⟨h.nn,h.pos⟩,h.first⟩,h.second⟩,fun h =>
      ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [he]
  exact ((h₁.inter h₂).inter h₃).inter h₄

open scoped Classical in
lemma updates_test (hx : Earlier ℱ X₀) (hy : Earlier ℱ Y₀)
    (hj : MarkReal ℱ J) (hk : MarkReal ℱ K) (he : MarkReal ℱ E) (hr : MarkTest ℱ ρ) :
    MarkReal ℱ fun q => if updates X₀ Y₀ J K E ρ q then (0:ℝ) else 1 := by
  let _ := pred ℱ
  have hu : MeasurableSet {p : Entry Ω | updates X₀ Y₀ J K E ρ (p.1.2,p.1.1,p.2)} := by
    exact measurable_update hx.mark hy.mark hj hk he (mark_rate hr)
  exact Measurable.ite hu measurable_const measurable_const

theorem updates_roll [IsProbabilityMeasure P] (N : Noise a P ℱ) (ht : 0 ≤ T) (hac : Q ≪ P)
    (hx : Earlier ℱ X₀) (hy : Earlier ℱ Y₀)
    (hj : MarkReal ℱ J) (hk : MarkReal ℱ K) (he : MarkReal ℱ E) (hr : MarkTest ℱ ρ)
    (hu : ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      updates X₀ Y₀ J K E ρ (w,p)) :
    ∀ᵐ q ∂roll Q a 0 T, updates X₀ Y₀ J K E ρ q := by
  classical
  have hh := from_marks (first_balance N ht) (updates_test hx hy hj hk he hr) (MarkReal.const ℱ 0)
    (hu.mono fun _ h p hp hn => ite_eq_left (h p hp hn))
  have hν : roll Q a 0 T ≪ roll P a 0 T := hac.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [hν.ae_le hh] with q hq
  by_contra h
  simp [impulse,h] at hq

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.updates_test
#print axioms StableHeat.Growth.Sampling.Quadratic.updates_roll

