import checks.RightHaltGrid

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def running (τ : World → WithTop ℝ) (s : ℝ) : Set World := {w | ↑s < τ w}

lemma running_read (hτ : IsStoppingTime (flow a) τ) (s) :
    MeasurableSet[flow a s] (running τ s) := by
  simpa only [running,compl_ofPred,not_le] using (hτ s).compl

lemma running_meas (hτ : IsStoppingTime (flow a) τ) (s) :
    MeasurableSet (running τ s) := (flow a).le _ _ (running_read hτ s)

def gridValue (D : ℝ → World → ℝ) (τ : World → WithTop ℝ)
    (s t : ℝ) (n l : ℕ) (w : World) := D (rounded τ s t n w l) w

lemma grid_inc (ht : s ≤ t) (D τ n l) :
    gridValue D τ s t n (l+1) = gridValue D τ s t n l +
      (running τ (knot s t n l)).indicator (D (knot s t n (l+1)) - D (knot s t n l)) := by
  ext w
  simp only [gridValue,Pi.add_apply,rounded_succ]
  by_cases he : ↑(knot s t n l) < τ w
  · rw [ite_eq_left he,indicator_of_mem he,Pi.sub_apply,rounded_now ht he,add_sub_cancel]
  rw [ite_eq_right he,indicator_of_notMem he,add_zero]

lemma grid_int (ht : s ≤ t) (hτ : IsStoppingTime (flow a) τ)
    (hi : ∀ t, Integrable (D t) (base a)) (n l) :
    Integrable (gridValue D τ s t n l) (base a) := by
  induction l with
  | zero => exact hi s
  | succ l ih =>
    rw [grid_inc ht]
    exact ih.add (((hi _).sub (hi _)).indicator (running_meas hτ _))

lemma grid_step (ht : s ≤ t) (hτ : IsStoppingTime (flow a) τ)
    (hi : ∀ t, Integrable (D t) (base a)) (n l : ℕ) (A : Set World) :
    (∫ w in A, gridValue D τ s t n (l+1) w ∂base a) =
    (∫ w in A, gridValue D τ s t n l w ∂base a) +
    ((∫ w in A ∩ running τ (knot s t n l), D (knot s t n (l+1)) w ∂base a) -
     ∫ w in A ∩ running τ (knot s t n l), D (knot s t n l) w ∂base a) := by
  have hm := running_meas hτ (knot s t n l)
  rw [grid_inc ht,integral_add' (grid_int ht hτ hi n l).integrableOn
    (((hi _).sub (hi _)).indicator hm).integrableOn,setIntegral_indicator hm,
    integral_sub' (hi _).integrableOn (hi _).integrableOn]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.running_read
#print axioms StableHeat.Cut.Concentration.grid_inc
#print axioms StableHeat.Cut.Concentration.grid_int
#print axioms StableHeat.Cut.Concentration.grid_step

