import checks.LiteralSuccess

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized

/-- Bounds (4.22) on the literal event (4.21), with any admissible
history and fixed auxiliary randomizers. -/
theorem literal_single {U : Rule} {coins : Coins} {p : Mark}
    (hu : ∀ i, coins i ∈ Ioo (0:ℝ) 1) (hj : 1 ≤ U.j)
    (hs : Conditions a d B K U) (he : Envelope a d μ B K H.β H.z U)
    (ht : Uniform a (major a (relax U.H)) H)
    (hp : accepted U a d μ B K w coins p) :
    let θ := Selection.seed a d μ U.j (wipe p.1 w) p
    let m := U.massAt a d μ w p
    let E := literal_event H U.j a d p.2.1 θ
    3/5 ≤ (biased a d θ.1 θ.2 m).real E ∧
    (base a).real E ∈ Icc (3/(5*H.K)*m) (1/H.z*m) := by
  obtain ⟨G,_,_,_,_⟩ := he w coins hu p hp
  obtain ⟨_,hP,hQ⟩ := literal_event_ae G H hj p.2.1
  dsimp only
  rw [← measureReal_congr hP,← measureReal_congr hQ]
  exact accepted_single hu hj hs he ht hp

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.literal_single

