import StableHeat.Joint.Outside

/-! Pathwise compact containment of the rational skeleton. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Cross
def rat : Set ℝ := range (fun q : ℚ => (q:ℝ))
def times (T : ℝ) := rat ∩ Icc 0 T
lemma times_count (T) : (times T).Countable := (countable_range _).mono inter_subset_left

namespace Run
variable (R : Run a μ d)

lemma mass_fair (ht : 0 ≤ t) :
    Fair (dist a) (stages a) (times t) (fun s w => mass (R.X s w)) (fun w => mass (R.X t w)) where
  count := times_count _
  adapt := fun _ hs => Cut.mass_meas.comp (R.adapted _ hs.2.1)
  int := fun _ hs => (R.mass_budget hs.2.1).int
  term := (R.mass_budget ht).int
  nn := fun _ => mass_nn _
  mean := fun _ hs _ hA => (R.mass_set hs.2.1 hs.2.2 hA).symm

lemma heat_fair (ht : 0 ≤ t) (hf : BB f) (hc : Continuous f) (hp : ∀ y, 0 ≤ f y) :
    Fair (dist a) (stages a) (times t)
      (fun s w => eval (R.X s w) (P (t-s) f)) (fun w => eval (R.X t w) f) where
  count := times_count _
  adapt := fun _ hs => (eval_meas (hf.propagate _)).comp (R.adapted _ hs.2.1)
  int := fun _ hs => R.eval_int hs.2.1 (hf.propagate _) (P_cont hf hc _)
  term := R.eval_int ht hf hc
  nn := fun _ => eval_nn _ hp
  mean := fun _ hs _ hA => (R.heat_set hs.2.1 hs.2.2 hf hc hA).symm

lemma tails (ht : 0 ≤ t) {b : ℝ≥0} (hb : 0 < b) :
    ∀ᵐ w ∂dist a, ∃ K : Set ℝ, IsCompact K ∧ ∀ s ∈ times t, R.X s w Kᶜ ≤ b := by
  have hh (n) := R.heat_fair ht (outside_bb n) (outside_cont n) (outside_nn n)
  have he : Tendsto (fun n => ∫ w, eval (R.X t w) (outside n) ∂dist a) atTop (𝓝 0) := by
    simp_rw [R.mean ht (outside_bb _) (outside_cont _),← Cut.diffuse_dual μ ht (outside_bb _)]
    exact outside_small _
  have hp := small hh (half_pos (show 0 < (b:ℝ) from hb)) he
  filter_upwards [hp] with w hw
  obtain ⟨n,hn⟩ := hw
  refine ⟨_,isCompact_Icc (a := -((n:ℝ)+1)) (b := (n:ℝ)+1),fun s hs => ?_⟩
  have hi := outside_bound n (t-s) (R.X s w)
  rw [measureReal_def,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_toReal] at hi
  exact NNReal.coe_le_coe.mp (hi.trans (by linarith [hn s hs hs.2.1]))

lemma compact (ht : 0 ≤ t) :
    ∀ᵐ w ∂dist a, ∃ K : Set State, IsCompact K ∧ ∀ s ∈ times t, R.X s w ∈ K := by
  filter_upwards [(R.mass_fair ht).bounded,ae_all_iff.mpr
    (fun n => R.tails ht (weightAt_pos n))] with w hw hh
  obtain ⟨n,hn⟩ := hw
  choose K hk he using hh
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    ((n:ℝ≥0)+1) weightAt_zero hk (.inl inferInstance),fun s hs => ⟨?_,fun i => he i s hs⟩⟩
  exact NNReal.coe_le_coe.mp (by simpa [mass] using hn s hs hs.2.1)

end Run
end StableHeat.Joint
