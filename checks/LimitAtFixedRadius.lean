import checks.AvoidanceEvent
import checks.OpenTransferAtHalf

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

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)
open WindowLimit (limitChance open_lower limit_windows cutChance_mem)
variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

variable (q : Share H m) (hc : ∀ n, Couple a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n))
  (hw : Tendsto w₀ atTop (𝓝 m))
  (hl : Tendsto (fun n => WindowLimit.pathLaw a (d₀ n) (μ₀ n) (ν₀ n)) atTop
    (𝓝 (WindowLimit.limitLaw R S)))
  (hε : ε ∈ Ioc (0:ℝ) 1) (hp : 0 < c) (hb : ∀ n, c*ε^p₀ a ≤ w₀ n)
  (hm : MonotoneOn f (Icc 0 (1-ε))) (hf : Continuous f)
local notation "Pₙ" => (fun n => survive a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n) (1-ε) f)
include q hc hw hl hε hp hb hm hf

theorem fixed_radius (hr : r ∈ Ioo (0:ℝ) (ε/2)) :
    limitChance R S m (1-ε) r f - penalty a c ε r ≤ liminf (Pₙ) atTop := by
  have hd := WindowLimit.open_at_half q hc hw hl hε hr hf.continuousOn
  refine subtract_liminf (fun n => cutChance_mem (hc n) (1-ε) r f)
    (fun n => survive_mem (hc n) (1-ε) f) hd (fun n => ?_)
  have h := survival (hc n) hε hr hp (hb n) hm hf
  exact h.1.trans h.2.1

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.fixed_radius

