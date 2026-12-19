import checks.ClosedWindow

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


def outsideMass (x r : ℝ) (u : States) :=
  ((u.1 : Measure ℝ) - (u.2 : Measure ℝ)).real (cell x r)ᶜ

lemma outside_eq (ho : Ordered u) (x r : ℝ) :
    outsideMass x r u = net u - centerMass x r u := by
  unfold outsideMass centerMass
  rw [measureReal_compl (show MeasurableSet (cell x r) from measurableSet_Icc)]
  congr 1
  rw [Measure.real,Measure.sub_apply MeasurableSet.univ ho,
    ENNReal.toReal_sub_of_le (Measure.le_iff'.mp ho _) (measure_ne_top _ _),
    ← FiniteMeasure.ennreal_mass,← FiniteMeasure.ennreal_mass]
  rfl

lemma inside_outside (ho : Ordered u) :
    insideBall x r u ↔ outsideMass x r u ≤ net u / 4 := by
  rw [outside_eq ho,insideBall]
  constructor <;> intro h <;> linarith only [h]

/-- Lower semicontinuity of the mass of the open complement, for weak
convergence of both measures with the given ordering. -/
lemma outside_lower {ι : Type*} {l : Filter ι} {V : ι → States}
    (ho : Ordered u) (hv : Tendsto V l (𝓝 u)) (hp : ∀ᶠ i in l, Ordered (V i))
    (h : y < outsideMass x r u) :
    ∀ᶠ i in l, y < outsideMass x r (V i) := by
  rw [outside_eq ho] at h
  have hc := (tendsto_const_nhds (x := net u)).sub (center_limit ho x r)
  obtain ⟨n,hn⟩ := (hc.eventually (lt_mem_nhds h)).exists
  have hl := ((net_cont.sub (local_cont x r n)).tendsto u).comp hv
  filter_upwards [hp,hl.eventually (lt_mem_nhds hn)] with i hi he
  rw [outside_eq hi]
  exact lt_of_lt_of_le he (sub_le_sub_left (center_bound hi x r n) _)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.outside_eq
#print axioms StableHeat.Cut.Concentration.inside_outside
#print axioms StableHeat.Cut.Concentration.outside_lower

