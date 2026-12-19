import checks.ContactAtDip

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
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open Poisson (clockGrid grid_count grid_times)

def dip (a d : ℝ) (μ ν : State) (T : ℝ) (f : ℝ → ℝ) (w : World) :=
  entry T f (fun t => excess a d μ ν t w)

lemma dip_bounded (a d μ ν f) (hT : T ∈ Icc (0:ℝ) 1) :
    Bounded (flow a) (dip a d μ ν T f) := by
  refine ⟨?_,fun _ => Icc_subset_Icc_right hT.2 (entry_mem hT.1 ..)⟩
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe,dip,entry_lt hT.1]
  by_cases htt : T < t
  · simp [htt]
  let E := ⋃ s ∈ clockGrid T, ⋃ (_ : s < t), {w | excess a d μ ν s w < f s}
  have hE : MeasurableSet[flow a t] E := by
    refine MeasurableSet.biUnion (grid_count T) fun s _ => MeasurableSet.iUnion fun hs => ?_
    exact measurableSet_lt ((excess_meas ..).mono ((flow a).mono hs.le) le_rfl) measurable_const
  refine hE.congr ?_
  ext w
  simp [E,htt,and_comm,and_left_comm]

lemma dip_room (a d μ ν f) (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : T+r ≤ 1) :
    Room a (dip a d μ ν T f) r :=
  ⟨dip_bounded _ _ _ _ _ ⟨hT,by linarith⟩,hr,fun w =>
    (add_le_add_left (entry_mem hT f (fun t => excess a d μ ν t w)).2 r).trans ht⟩

lemma dip_exact (H : Couple a d μ ν m) (hT : 0 ≤ T) (hf : MonotoneOn f (Icc 0 T)) :
    dip a d μ ν T f =ᵐ[base a] fun w => debut T f (fun t => excess a d μ ν t w) := by
  filter_upwards [H.right] with w hw
  exact entry_exact hT hw hf

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.dip_bounded
#print axioms StableHeat.Cut.ShortDip.dip_room
#print axioms StableHeat.Cut.ShortDip.dip_exact

