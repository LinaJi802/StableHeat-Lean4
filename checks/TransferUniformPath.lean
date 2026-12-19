import checks.RemoveRadius
import checks.MultiByStopping
import checks.ProjectChangingLaw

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

lemma floored (hβ : 0 < β) (hz : 0 < z) (J) :
    let b := fun t => z*(grid J+t)^β
    MonotoneOn b (Icc 0 (1-grid J)) ∧ Continuous b ∧
    ∀ t ∈ Icc 0 (1-grid J), 0 < b t := by
  have he := grid_pos J
  refine ⟨fun s hs t _ h => mul_le_mul_of_nonneg_left
    (rpow_le_rpow (add_nonneg he.le hs.1) (add_le_add_right h _) hβ.le) hz.le,
    continuous_const.mul ((continuous_const.add continuous_id').rpow_const
      (fun _ => Or.inr hβ.le)),fun t ht => ?_⟩
  exact mul_pos hz (rpow_pos_of_pos (add_pos_of_pos_of_nonneg he ht.1) _)

theorem transfer (q : Share H m) (hc : ∀ n, Couple a (D₀ n) (μ₀ n) (ν₀ n) (w₀ n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hl : Tendsto (fun n => WindowLimit.pathLaw a (D₀ (φ n)) (μ₀ (φ n)) (ν₀ (φ n)))
      atTop (𝓝 (WindowLimit.limitLaw R S)))
    (hw : Tendsto w₀ atTop (𝓝 m))
    (hp : 0 < c) (hb : ∀ n, c*grid J^p₀ a ≤ w₀ n)
    (hβ : 0 < β) (hz : 0 < z)
    (hg : 9/10 ≤ (WindowLimit.target R S m).real
      {w | ∀ s ∈ Icc 0 (1-grid J), 2*z*(grid J+s)^β ≤ capital R.state S.state s w}) :
    ∃ n, Likely (biased a (D₀ n) (μ₀ n) (ν₀ n) (w₀ n)) (1/5)
      (LowerPath (excess a (D₀ n) (μ₀ n) (ν₀ n)) J β z) := by
  obtain ⟨hh,hf,hy⟩ := floored hβ hz J
  simp only [mul_assoc] at hg
  have hh' := survives q (fun n => hc (φ n)) (hw.comp hφ.tendsto_atTop) hl
    ⟨grid_pos J,grid_le J⟩ hp (fun _ => hb _) hh hf hy hg
  obtain ⟨n,hn⟩ := hh'.2.exists
  exact ⟨φ n,hn⟩

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.floored
#print axioms StableHeat.Cut.ShortDip.transfer

