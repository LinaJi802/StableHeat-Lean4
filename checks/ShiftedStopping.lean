import checks.PathwiseToLaw
import checks.MassMartingales
import checks.OptionalHistory
import checks.CutoffGate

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

lemma cutoff (h : Bounded ℱ ρ) : Cutoff ℱ 1 ρ := ⟨zero_le_one,h.mem,h.stop⟩

lemma time_meas (h : Bounded ℱ ρ) : Measurable ρ :=
  measurable_of_Iic fun t => ℱ.le _ _ (h.read t)

lemma delay (hτ : Bounded ℱ ρ) (hr : 0 ≤ r) (hb : ∀ w, ρ w+r ≤ 1) :
    Bounded ℱ (fun w => ρ w+r) := by
  refine ⟨?_,fun w => ⟨add_nonneg (hτ.mem w).1 hr,hb w⟩⟩
  intro t
  simp only [WithTop.coe_le_coe,← le_sub_iff_add_le]
  exact ℱ.mono (sub_le_self _ hr) _ (hτ.read _)

lemma at_start (hτ : Bounded (flow a) τ) (ht : τ ω < p.1) :
    τ (mark a ω p) = τ ω := by
  have h₁ : τ (mark a ω p) ≤ τ ω :=
    ((hτ.read (τ ω)).2 ω p ht).mpr (show τ ω ≤ τ ω from le_rfl)
  exact h₁.antisymm (((hτ.read _).2 ω p (h₁.trans_lt ht)).mp (mem_ofPred.mpr le_rfl))

lemma before (hτ : Bounded (flow a) τ) {q : Mark} (hp : p.1 ≤ q.1) :
    τ (mark a ω q) < p.1 ↔ τ ω < p.1 := by
  refine ⟨fun h => ?_,fun h => by rw [at_start hτ (h.trans_le hp)]; exact h⟩
  exact lt_of_le_of_lt (((hτ.read _).2 ω q (h.trans_le hp)).mp (mem_ofPred.mpr le_rfl)) h

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.cutoff
#print axioms StableHeat.Cut.ShortDip.time_meas
#print axioms StableHeat.Cut.ShortDip.delay
#print axioms StableHeat.Cut.ShortDip.at_start
#print axioms StableHeat.Cut.ShortDip.before

