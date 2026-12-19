import checks.TransportAtAcceptance

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)

variable {φ : Snapshot → World → ℝ≥0∞} {ψ : Snapshot → ℝ≥0∞} {r : Snapshot}
local notation "Pₐ" => acceptedLaw U a d μ C K i
local notation "ℋ" => information U a d μ i
local notation "𝒲" => Prod.fst ∘ laterSample U a i

open Growth hiding base
variable {Y : ℝ → ℝ≥0∞} {V₀ : ℕ → ℝ → ℝ} {R : States}
local notation "Qₐ" => tiltedAccepted U a d μ C K i

variable {Y₁ : Snapshot → ℝ → ℝ≥0∞} {s : ℝ}

variable {E : Set (Snapshot × World)}
/-- (3.20) on the original sample space with an accepted rank, without
fixing the initial data in advance. The event can involve the entire
recorded information, and the new noise through age s. -/
theorem Conditions.transport (h : Conditions a d C K U) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) (hY : Measurable (uncurry Y₁))
    (hE : MeasurableSet E)
    (hF : ∀ r, MeasurableSet[Cloud.flow a s] {w | (r,w) ∈ E}) :
    (∫⁻ v in checkLater U a d μ i ⁻¹' E,
      readMass (Y₁ (ℋ v)) (runPair a d t (ℋ v) (𝒲 v)) ∂Qₐ) =
      ∫⁻ v in checkLater U a d μ i ⁻¹' E,
      readMass (positiveHeat (t-s) (Y₁ (ℋ v))) (runPair a d s (ℋ v) (𝒲 v)) ∂Qₐ := by
  have hZ := heat_parameter (t-s) hY
  rw [h.integrate_on hE (observedTest_meas a d t hY) (h.observed_eq (hs.trans hst) hY),
    h.integrate_on hE (observedTest_meas a d s hZ) (h.observed_eq hs hZ)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.starts μ i] with v hv
  have hy : Measurable (Y₁ (ℋ v)) := hY.comp (measurable_const.prodMk measurable_id')
  exact hv.transport hs hst ht hy (hF (ℋ v))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Conditions.transport

