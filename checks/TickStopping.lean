import checks.CeilingTime

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


/-- A bounded, real-valued stopping time on the same filtration. -/
structure Bounded (ℱ : Filtration ℝ m) (τ : Ω → ℝ) : Prop where
  stop : IsStoppingTime ℱ (fun w => (τ w : WithTop ℝ))
  mem : ∀ w, τ w ∈ Icc (0:ℝ) 1

namespace Bounded
variable (G : Bounded ℱ τ)
include G

lemma read (t : ℝ) : MeasurableSet[ℱ t] {w | τ w ≤ t} := by
  simpa only [WithTop.coe_le_coe] using G.stop t

lemma rounded (n : ℕ) : Bounded ℱ (fun w => tick n (τ w)) := by
  refine ⟨?_,fun w => ⟨(G.mem w).1.trans (tick_ge ..),tick_le _ (G.mem w).2⟩⟩
  intro t
  have hn : 0 < (n:ℝ)+1 := by positivity
  have he : {w | (tick n (τ w) : WithTop ℝ) ≤ ↑t} =
      ⋃ j : ℕ, ⋃ (_ : (j:ℝ) / (n+1 : ℝ) ≤ t), {w | τ w ≤ (j:ℝ)/(n+1 : ℝ)} := by
    ext w
    simp only [Set.mem_ofPred_eq,WithTop.coe_le_coe,Set.mem_iUnion]
    constructor
    · exact fun h => ⟨⌈τ w * ((n:ℝ)+1)⌉₊,h,tick_ge n (τ w)⟩
    rintro ⟨j,hj,h⟩
    have hi := Nat.ceil_le.mpr ((le_div_iff₀ hn).mp h)
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hn.le) hj
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ℱ.mono hj _ (G.read _)

lemma cap (hr : 0 ≤ r) : Bounded ℱ (fun w => min (τ w) r) := by
  refine ⟨?_,fun w => ⟨le_min (G.mem w).1 hr,(min_le_left ..).trans (G.mem w).2⟩⟩
  simpa only [WithTop.coe_min] using G.stop.min (isStoppingTime_const ℱ r)

end Bounded

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.Bounded.read
#print axioms StableHeat.Growth.SourceStop.Bounded.rounded
#print axioms StableHeat.Growth.SourceStop.Bounded.cap

