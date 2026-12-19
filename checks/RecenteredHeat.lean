import checks.SnapshotTests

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

lemma Conditions.observed_eq (h : Conditions a d C K U) (ht : 0 ≤ t)
    (hY : Measurable (uncurry Y₁)) :
    ∀ᵐ v ∂Qₐ, readMass (Y₁ (ℋ v)) (runPair a d t (ℋ v) (𝒲 v)) =
      observedTest a d t Y₁ (ℋ v) (𝒲 v) := by
  filter_upwards [h.accepted_pair (μ := μ) (i := i) ht] with v hv
  have hy : Measurable (Y₁ (ℋ v)) := hY.comp (measurable_const.prodMk measurable_id')
  exact read_limit hv.2.1 hv.2.2 (boundedAt_spec hy)

lemma Conditions.random_test (h : Conditions a d C K U) (ht : t ∈ Icc (0:ℝ) 1)
    (hψ : Measurable ψ) (hY : Measurable (uncurry Y₁)) :
    (∫⁻ v, ψ (ℋ v) * readMass (Y₁ (ℋ v)) (runPair a d t (ℋ v) (𝒲 v)) ∂Qₐ) =
      ∫⁻ v, ψ (ℋ v) * positiveHeat t (Y₁ (ℋ v)) (ℋ v).1.2.1 ∂Pₐ := by
  refine h.integrate_readout (φ := observedTest a d t Y₁)
    (g := fun r => positiveHeat t (Y₁ r) r.1.2.1) hψ
      (observedTest_meas a d t hY) (h.observed_eq ht.1 hY) ?_
  intro r hr
  have hy : Measurable (Y₁ r) := hY.comp (measurable_const.prodMk measurable_id')
  exact hr.heat ht hy (boundedAt_spec hy)

/-- In coordinates centered at the accepted point, the conditional mean
is the heat flow from zero. The right side has no background dependence. -/
theorem Conditions.from_origin (h : Conditions a d C K U) (ht : t ∈ Icc (0:ℝ) 1)
    (hψ : Measurable ψ) (hy : Measurable Y) :
    (∫⁻ v, ψ (ℋ v) * readMass (fun y => Y (y-(ℋ v).1.2.1)) (runPair a d t (ℋ v) (𝒲 v)) ∂Qₐ) =
      positiveHeat t Y 0 * (∫⁻ v, ψ (ℋ v) ∂Qₐ) := by
  let g := fun r : Snapshot => fun y => Y (y-r.1.2.1)
  have hY : Measurable (uncurry g) :=
    hy.comp (measurable_snd.sub measurable_fst.fst.snd.fst)
  have hv (r : Snapshot) : positiveHeat t (g r) r.1.2.1 = positiveHeat t Y 0 := by
    simp [positiveHeat,g]
  have hg := congrArg (fun m => ∫⁻ r, ψ r ∂m) (h.unchanged_history μ i)
  rw [lintegral_map hψ (information_meas ..),lintegral_map hψ (information_meas ..)] at hg
  refine (h.random_test (Y₁ := g) ht hψ hY).trans ?_
  have hj : Measurable (fun v => ψ (ℋ v)) := hψ.comp (information_meas ..)
  rw [hg,mul_comm,← lintegral_mul_const _ hj]
  exact lintegral_congr fun v => congrArg (ψ (ℋ v) * ·) (hv (ℋ v))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Conditions.observed_eq
#print axioms StableHeat.Selection.Randomized.Conditions.random_test
#print axioms StableHeat.Selection.Randomized.Conditions.from_origin

