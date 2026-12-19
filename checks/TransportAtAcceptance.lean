import checks.RecenteredHeat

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
def checkLater (U : Rule) (a d : ℝ) (μ : State) (i : ℕ) (o : Outcome) :=
  (information U a d μ i o,(laterSample U a i o).1)

lemma Conditions.integrate_on (h : Conditions a d C K U)
    (hE : MeasurableSet E) (hm : Measurable (uncurry φ))
    {f : Outcome → ℝ≥0∞} (he : ∀ᵐ v ∂Qₐ, f v = φ (ℋ v) (𝒲 v)) :
    (∫⁻ v in checkLater U a d μ i ⁻¹' E, f v ∂Qₐ) =
      ∫⁻ v, ∫⁻ w in {w | (ℋ v,w) ∈ E}, φ (ℋ v) w ∂fixedQ a d (ℋ v) ∂Pₐ := by
  have hx : Measurable (checkLater U a d μ i) :=
    (information_meas ..).prodMk (laterSample_meas ..).fst
  have hh : Measurable (uncurry (fun r w => flag ((r,w) ∈ E) * φ r w)) :=
    (mflag (I := fun z => z ∈ E) hE).mul hm
  rw [lintegral_congr_ae (ae_restrict_of_ae he)]
  refine (flag_set _ (I := fun v => checkLater U a d μ i v ∈ E) (hx hE) _).symm.trans ?_
  refine (tilt_conditional (U := U) (d := d) (C := C) (K := K) (μ := μ) (i := i)
    (φ := fun r w => flag ((r,w) ∈ E) * φ r w) h.ha hh).trans ?_
  refine lintegral_congr fun v => ?_
  exact flag_set _ (I := fun w => (ℋ v,w) ∈ E)
    ((measurable_const.prodMk measurable_id') hE) _

lemma Starts.transport (h : Starts a d U r)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hy : Measurable Y)
    (hW : MeasurableSet[flow a s] W) :
    (∫⁻ w in W, observedTest a d t (fun _ => Y) r w ∂fixedQ a d r) =
      ∫⁻ w in W, observedTest a d s (fun _ => positiveHeat (t-s) Y) r w ∂fixedQ a d r := by
  let Q := fixedQ a d r
  have : IsProbabilityMeasure Q := h.couple.prob
  let readNow := normalizedPositive (Cut.state a d (seedOf r).1) (Cut.state a d (seedOf r).2)
  have hh := cutoff_positive_heat h.couple hs hst ht hy
  have he : (∫⁻ w in W, readNow Y t w ∂Q) =
      ∫⁻ w in W, readNow (positiveHeat (t-s) Y) s w ∂Q :=
    (setLIntegral_condLExp ((Cloud.flow a).le s) Q (readNow Y t) hW).symm.trans
      (lintegral_congr_ae (ae_restrict_of_ae hh))
  have hm : Measurable (positiveHeat (t-s) Y) := by
    have hx : Measurable (fun z : ℝ × ℝ => Y (z.1 + √(t-s) * z.2)) :=
      hy.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    exact hx.lintegral_prod_right
  refine Eq.trans ?_ (he.trans ?_)
  · exact lintegral_congr_ae (ae_restrict_of_ae
      ((CutPair h.couple).represent ⟨hs.trans hst,ht⟩ (boundedAt_spec hy)).symm)
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((CutPair h.couple).represent ⟨hs,hst.trans ht⟩ (boundedAt_spec hm)))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Conditions.integrate_on
#print axioms StableHeat.Selection.Randomized.Starts.transport

