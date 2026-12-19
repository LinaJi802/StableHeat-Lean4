import checks.AcceptedInputs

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

/-- The law used for the fixed initial information in Section 3. -/
theorem condition_accepted (ha : a ∈ Ioo (1:ℝ) 2) (U d μ C K i)
    (hf : Measurable (uncurry φ)) :
    (∫⁻ v, φ (information U a d μ i v) (laterSample U a i v).1 ∂acceptedLaw U a d μ C K i) =
      ∫⁻ v, ∫⁻ w, φ (information U a d μ i v) w ∂base a ∂acceptedLaw U a d μ C K i := by
  let f := fun z : Snapshot × Outcome => φ z.1 z.2.1
  have hm : Measurable f := hf.comp (measurable_fst.prodMk measurable_snd.fst)
  refine ((fresh_at_acceptance ha U d μ C K i).lintegral_comp hm).trans ?_
  rw [lintegral_prod _ hm.aemeasurable,lintegral_map
    (hm.lintegral_prod_right (ν := sample a)) (information_meas ..)]
  refine lintegral_congr fun v => ?_
  have h : Measurable (φ (information U a d μ i v)) :=
    hf.comp (measurable_const.prodMk measurable_id')
  exact (measurePreserving_fst : MeasurePreserving Prod.fst (sample a) (base a)).lintegral_comp h

def tilt (a d : ℝ) (r : Snapshot) (w : World) :=
  ENNReal.ofReal (net (evolve a d (seedOf r) 1 w) / firstMass r)

lemma seedOf_meas : Measurable seedOf := measurable_snd.snd.snd.snd

lemma tilt_meas (a d) : Measurable (uncurry (tilt a d)) :=
  ((Cut.mnet ((Cut.mstate_of a d (seedOf_meas.fst.comp measurable_fst)
    measurable_const measurable_snd).prodMk
      (Cut.mstate_of a d (seedOf_meas.snd.comp measurable_fst)
        measurable_const measurable_snd))).div ((Cut.mnet seedOf_meas).comp measurable_fst)).ennreal_ofReal

abbrev fixedQ (a d : ℝ) (r : Snapshot) :=
  Cut.biased a d (seedOf r).1 (seedOf r).2 (firstMass r)

def tiltedAccepted (U : Rule) (a d : ℝ) (μ : State) (C K : ℝ) (i : ℕ) :=
  (acceptedLaw U a d μ C K i).withDensity
    (fun v => tilt a d (information U a d μ i v) (laterSample U a i v).1)

lemma fixedQ_eq (a d r) :
    fixedQ a d r = (Cloud.base a).withDensity (tilt a d r) := rfl

lemma weighted_conditional (ha : a ∈ Ioo (1:ℝ) 2)
    {g : Snapshot → World → ℝ≥0∞} (hg : Measurable (uncurry g)) (hf : Measurable (uncurry φ)) :
    (∫⁻ v, φ (ℋ v) (𝒲 v) ∂(Pₐ).withDensity (fun v => g (ℋ v) (𝒲 v))) =
      ∫⁻ v, ∫⁻ w, φ (ℋ v) w ∂(Cloud.base a).withDensity (g (ℋ v)) ∂Pₐ := by
  have h := (information_meas U a d μ i).prodMk (laterSample_meas U a i).fst
  have h₁ : Measurable (fun v => g (ℋ v) (𝒲 v)) := hg.comp h
  have h₂ : Measurable (fun v => φ (ℋ v) (𝒲 v)) := hf.comp h
  rw [lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
  simp only [Pi.mul_apply]
  refine (condition_accepted (φ := fun r w => g r w * φ r w)
    ha U d μ C K i (hg.mul hf)).trans ?_
  refine lintegral_congr fun v => ?_
  have h₃ : Measurable (g (ℋ v)) := hg.comp (measurable_const.prodMk measurable_id')
  have hφ : Measurable (φ (ℋ v)) := hf.comp (measurable_const.prodMk measurable_id')
  exact (lintegral_withDensity_eq_lintegral_mul (base a) h₃ hφ).symm

theorem tilt_conditional (ha : a ∈ Ioo (1:ℝ) 2) (hf : Measurable (uncurry φ)) :
    (∫⁻ v, φ (ℋ v) (𝒲 v) ∂tiltedAccepted U a d μ C K i) =
      ∫⁻ v, ∫⁻ w, φ (ℋ v) w ∂fixedQ a d (ℋ v) ∂Pₐ := by
  simp_rw [fixedQ_eq]
  exact weighted_conditional ha (tilt_meas a d) hf

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.condition_accepted
#print axioms StableHeat.Selection.Randomized.tilt_meas
#print axioms StableHeat.Selection.Randomized.tilt_conditional

