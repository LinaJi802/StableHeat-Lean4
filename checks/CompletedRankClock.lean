import checks.PickThroughTime

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

abbrev Draw (a : ℝ) := Aug (sample a)
abbrev law (a : ℝ) := (sample a).completion
def usual (a : ℝ) := augment (sample a) (histories a)

instance complete_history (a) : (usual a).IsComplete (law a) := by
  unfold usual law
  infer_instance

instance right_history (a) : (usual a).IsRightContinuous := by
  unfold usual
  infer_instance

def atTwo (a : ℝ) (j k : ℕ) (o : Draw a) := byTwo a j k (forget (sample a) o)

lemma stop_known (a j k) : IsStoppingTime (usual a) (atTwo a j k) :=
  fun t => augment_adapted (sample a) (histories a) t (through_two_stops a j k t)

@[instance_reducible] def information (a : ℝ) (j k : ℕ) :=
  (stop_known a j k).measurableSpace

lemma information_le (a j k) : information a j k ≤ inferInstanceAs (MeasurableSpace (Draw a)) :=
  (stop_known a j k).measurableSpace_le

lemma read_at_stop (h : ∀ t : ℝ, ∃ B : Set Outcome, MeasurableSet[histories a t] B ∧
    (E ∩ {o | byTwo a j k o ≤ ↑t}) =ᵐ[sample a] B) :
    MeasurableSet[information a j k] (forget (sample a) ⁻¹' E) := by
  have hi (t : ℝ) : MeasurableSet[usual a t] (forget (sample a) ⁻¹' E ∩
      {o | atTwo a j k o ≤ ↑t}) := by
    obtain ⟨B,hB,he⟩ := h t
    exact ⟨B,hB,he⟩
  refine ⟨le_iSup (fun t => usual a t) (2:ℝ) _ ?_,hi⟩
  have he : {o | atTwo a j k o ≤ ↑(2:ℝ)} = univ :=
    eq_univ_of_forall (fun o => clock_two ..)
  simpa only [he,inter_univ] using hi 2

def atRankTime (a : ℝ) (j k : ℕ) (o : Outcome) := (byTwo a j k o).untopA

lemma clock_coe (a j k o) : ↑(atRankTime a j k o) = byTwo a j k o := by
  have ht := ne_top_of_le_ne_top WithTop.coe_ne_top (clock_two a j k o)
  unfold atRankTime
  generalize byTwo a j k o = q at *
  lift q to ℝ using ht
  rfl

lemma clock_read (a j k) (t : ℝ) :
    MeasurableSet[histories a t] {o | atRankTime a j k o ≤ t} := by
  have he : {o | atRankTime a j k o ≤ t} = {o | byTwo a j k o ≤ ↑t} := by
    ext o
    change atRankTime a j k o ≤ t ↔ byTwo a j k o ≤ ↑t
    rw [← WithTop.coe_le_coe,clock_coe]
  rw [he]
  exact through_two_stops a j k t

lemma clock_meas (a j k) : Measurable (atRankTime a j k) :=
  measurable_of_Iic fun t => (histories a).le _ _ (clock_read a j k t)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.complete_history
#print axioms StableHeat.Cut.Ranked.right_history
#print axioms StableHeat.Cut.Ranked.stop_known
#print axioms StableHeat.Cut.Ranked.information_le
#print axioms StableHeat.Cut.Ranked.read_at_stop
#print axioms StableHeat.Cut.Ranked.clock_coe
#print axioms StableHeat.Cut.Ranked.clock_meas

