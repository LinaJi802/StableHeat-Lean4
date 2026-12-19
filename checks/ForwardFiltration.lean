import checks.MassAfterStopping

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

structure Room (a : ℝ) (τ : World → ℝ) (r : ℝ) : Prop where
  start : Bounded (flow a) τ
  length : 0 ≤ r
  finish : ∀ w, τ w+r ≤ 1

namespace Room
variable (G : Room a τ r)
include G

lemma advance (hv : s ∈ Icc (0:ℝ) r) : Bounded (flow a) (fun w => τ w+s) :=
  delay G.start hv.1 (fun w => (add_le_add_right hv.2 _).trans (G.finish w))

lemma last : Bounded (flow a) (fun w => τ w+r) := G.advance ⟨G.length,le_rfl⟩

lemma between (s) : Bounded (flow a) (fun w => τ w+min (max s 0) r) :=
  G.advance ⟨le_min (le_max_right ..) G.length,min_le_right ..⟩

def filtration : Filtration ℝ (inferInstance : MeasurableSpace World) where
  seq t := (G.between t).stop.measurableSpace
  mono' i j hij := (G.between i).stop.measurableSpace_mono (G.between j).stop
    (fun _ => WithTop.coe_le_coe.mpr (add_le_add_right (min_le_min_right r
      (max_le_max_right _ hij)) _))
  le' i := (G.between i).stop.measurableSpace_le

lemma read_at (hs : s ∈ Icc (0:ℝ) r) :
    G.filtration s = (G.advance hs).stop.measurableSpace := by
  change (G.between s).stop.measurableSpace = _
  have he : min (max s 0) r = s := by rw [max_eq_left hs.1,min_eq_left hs.2]
  exact le_antisymm
    ((G.between s).stop.measurableSpace_mono (G.advance hs).stop
      fun w => WithTop.coe_le_coe.mpr (by rw [he]))
    ((G.advance hs).stop.measurableSpace_mono (G.between s).stop
      fun w => WithTop.coe_le_coe.mpr (by rw [he]))

lemma since (hs : s ∈ Icc (0:ℝ) r) :
    G.start.stop.measurableSpace ≤ G.filtration s := by
  rw [G.read_at hs]
  exact G.start.stop.measurableSpace_mono (G.advance hs).stop fun w =>
    WithTop.coe_le_coe.mpr (le_add_of_nonneg_right hs.1)

lemma final_le (hs : s ∈ Icc (0:ℝ) r) :
    G.filtration s ≤ G.last.stop.measurableSpace := by
  rw [G.read_at hs]
  exact (G.advance hs).stop.measurableSpace_mono G.last.stop fun w =>
    WithTop.coe_le_coe.mpr (add_le_add_right hs.2 _)

end Room

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.Room.advance
#print axioms StableHeat.Cut.ShortDip.Room.last
#print axioms StableHeat.Cut.ShortDip.Room.between
#print axioms StableHeat.Cut.ShortDip.Room.read_at
#print axioms StableHeat.Cut.ShortDip.Room.since
#print axioms StableHeat.Cut.ShortDip.Room.final_le

