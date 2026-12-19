import checks.SuccessConstants
import checks.Inverse

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

/-- Expression (4.21) in absolute space coordinates with origin x.  Both
closed-interval masses are evaluated before taking their difference. -/
def all_times (H : Target) (j : ℕ) (x : ℝ) (X : ℝ → States) :=
  let M t := mass (X t).1 - mass (X t).2
  (∀ t ∈ Icc 0 (1-grid j), H.z * (grid j+t)^H.β ≤ M t) ∧
  M (1-grid j) ≤ H.K ∧
  ∀ i : ℕ, let r := (1/2:ℝ)^i
           let I := Icc (x-r/8) (x+r/8)
           ∀ t ∈ Icc 0 (2*(H.b*r^(2+H.δ))),
             3*M t/4 ≤ ((X t).1 : Measure ℝ).real I - ((X t).2 : Measure ℝ).real I

theorem all_times_iff (hc : regularPair X) (ho : ∀ t, Ordered (X t)) :
    recorded H j x X ↔ all_times H j x X := by
  rw [recorded_iff hc ho]
  have hh (t r) : centerMass x r (X t) =
      ((X t).1 : Measure ℝ).real (cell x r) - ((X t).2 : Measure ℝ).real (cell x r) := by
    unfold centerMass Measure.real
    rw [Measure.sub_apply (show MeasurableSet (cell x r) from measurableSet_Icc) (ho t),
       ENNReal.toReal_sub_of_le (Measure.le_iff'.mp (ho t) _) (measure_ne_top _ _)]
  simp only [succeeds,insideBall,hh]
  rfl

def literal_event (H : Target) (j : ℕ) (a d x : ℝ) (u : States) :=
  {w | all_times H j x (walk a d u w)}

/-- The event with uncountable time requirements has one and the same
adapted version under the ordinary and size-biased laws. -/
theorem literal_event_ae (G : Couple a d u.1 u.2 m) (H : Target) (hj : 1 ≤ j) (x) :
    MeasurableSet[flow a (horizon j)] (success H j a d x u) ∧
    success H j a d x u =ᵐ[base a] literal_event H j a d x u ∧
    success H j a d x u =ᵐ[biased a d u.1 u.2 m] literal_event H j a d x u := by
  have h : success H j a d x u =ᵐ[base a] literal_event H j a d x u := by
    filter_upwards [walk_regular G.ha G.hd u,G.ordered] with w hr ho
    exact all_times_iff hr ho
  exact ⟨read H hj a d x u,h,G.equivalence.1.ae_le h⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.all_times_iff
#print axioms StableHeat.Cut.Concentration.literal_event_ae

