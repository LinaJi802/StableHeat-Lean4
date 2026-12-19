import checks.TiltedHistory
import checks.Monotone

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

abbrev runPair (a d t : ℝ) (r : Snapshot) (w : World) := evolve a d (seedOf r) t w

lemma runPair_meas (a d t) : Measurable (uncurry (runPair a d t)) :=
  (Cut.mstate_of a d (seedOf_meas.fst.comp measurable_fst) measurable_const measurable_snd).prodMk
    (Cut.mstate_of a d (seedOf_meas.snd.comp measurable_fst) measurable_const measurable_snd)

lemma Conditions.runs (h : Conditions a d C K U) :
    ∀ᵐ v ∂Pₐ, BothOrientations (fun s => runPair a d s (ℋ v) (𝒲 v)) (statesAt a d μ U.j i v.1) ∧
      (∀ t ≥ 0, Ordered (runPair a d t (ℋ v) (𝒲 v))) ∧
      future a (pick a U.j i v.1).1 (T a U.j i v).1 = 𝒲 v := by
  have hh := (ae_restrict_iff' (moccurs a U.j i)).mp (shared_at_rank h.ha h.hd.1 μ U.j i)
  filter_upwards [ae_restrict_mem (acceptedIndex_meas ..),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hh)] with v hv hw
  exact hw hv.1

lemma Conditions.unbiased_floor (h : Conditions a d C K U) (ht : 0 ≤ t) :
    ∀ᵐ v ∂Pₐ, 0 < Cut.fade a d t * firstMass (ℋ v) ∧
      Cut.fade a d t * firstMass (ℋ v) ≤ net (runPair a d t (ℋ v) (𝒲 v)) := by
  have he : Measurable (fun z : Snapshot × World => Cut.fade a d t * firstMass z.1) :=
    measurable_const.mul ((Cut.mnet seedOf_meas).comp measurable_fst)
  refine after_ae (G := fun r w => 0 < Cut.fade a d t * firstMass r ∧
      Cut.fade a d t * firstMass r ≤ net (runPair a d t r w)) h.ha
    ((measurableSet_lt (measurable_const (a := (0:ℝ))) he).inter
      (measurableSet_le he (Cut.mnet (runPair_meas a d t)))) ?_
  filter_upwards [h.starts μ i] with v hv
  filter_upwards [Cut.good h.ha h.hd.1 (seedOf (ℋ v)).1,
    Cut.good h.ha h.hd.1 (seedOf (ℋ v)).2] with w hm hn
  exact hv.couple.exponential_lower hm hn ht

theorem Conditions.accepted_pair (h : Conditions a d C K U) (ht : 0 ≤ t) :
    ∀ᵐ v ∂tiltedAccepted U a d μ C K i,
      BothOrientations (fun s => runPair a d s (ℋ v) (𝒲 v)) (statesAt a d μ U.j i v.1) ∧
      Ordered (runPair a d t (ℋ v) (𝒲 v)) ∧ 0 < net (runPair a d t (ℋ v) (𝒲 v)) := by
  refine (h.tilt_equivalent (μ := μ) (i := i)).1.ae_le ?_
  filter_upwards [h.runs,h.unbiased_floor ht] with v hv hw
  exact ⟨hv.1,hv.2.1 t ht,hw.1.trans_le hw.2⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.runPair_meas
#print axioms StableHeat.Selection.Randomized.Conditions.runs
#print axioms StableHeat.Selection.Randomized.Conditions.unbiased_floor
#print axioms StableHeat.Selection.Randomized.Conditions.accepted_pair

