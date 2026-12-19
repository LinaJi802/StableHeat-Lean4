import checks.MeasurablePairSurvival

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
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

variable {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {U₁ U₂ : Λ → States}
  {x₁ x₂ R : Λ → ℝ}

lemma short_meas (H : Target) (a d i) (hu : Measurable U₁) (hv : Measurable U₂)
    (hx : Measurable x₁) (hy : Measurable x₂) (hw : Measurable W) :
    Measurable (fun l => shortValue H a d (x₁ l) (x₂ l) i (U₁ l) (U₂ l) (W l)) := by
  have he := mwalk a d hu hw (measurable_const (a := H.pause i))
  have he' := mwalk a d hv hw (measurable_const (a := H.pause i))
  have hm := lenses_alive a d (grid i) (H.pause i) hu hv hx hy hw
  have h := ((mlocalTest (grid i) he hx).mul (mlocalTest (grid i) he' hy)).indicator hm
  convert h using 1
  funext l
  by_cases hl : W l ∈ running (pairExit a d (U₁ l) (U₂ l)
      (lens (grid i) (x₁ l)) (lens (grid i) (x₂ l))) (H.pause i)
  · simp only [shortValue,survivalValue,Set.indicator,mem_ofPred_eq,ite_eq_left hl]
    rfl
  simp only [shortValue,survivalValue,Set.indicator,mem_ofPred_eq,ite_eq_right hl]

def requisite (H : Target) (a d x y s : ℝ) (j i : ℕ) (u v : States) : Set World :=
  (if H.pause i ≤ s then {_w | H.level i ≤ net u}
   else atPause a d u v (lens (grid i) x) (lens (grid i) y) (H.pause i) (H.level i)) ∩
    {w | H.z ≤ net (evolve a d v (horizon j) w)}

lemma requisite_read (H : Target) (a d x y s j i) (hu : Measurable U₁) (hv : Measurable U₂)
    (hw : Measurable W) :
    MeasurableSet {l | W l ∈ requisite H a d x y s j i (U₁ l) (U₂ l)} := by
  have ht := measurableSet_le (measurable_const (a := H.z))
    (mnet (mwalk a d hv hw (measurable_const (a := horizon j))))
  unfold requisite
  split
  · exact (measurableSet_le measurable_const (mnet hu)).inter ht
  have h₁ := mwalk a d hu hw (measurable_const (a := H.pause i))
  have h₂ := mwalk a d hv hw (measurable_const (a := H.pause i))
  exact ((lenses_alive a d (grid i) (H.pause i) hu hv (measurable_const (a := x))
    (measurable_const (a := y)) hw).inter
    ((measurableSet_le measurable_const (mlocalTest _ h₁ measurable_const)).inter
      (measurableSet_le (mnet h₂) (measurable_const.mul
        (mlocalTest _ h₂ measurable_const))))).inter ht

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.short_meas
#print axioms StableHeat.Cut.Concentration.requisite_read

