import checks.AverageToWeightedLaw

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p


set_option synthInstance.maxSize 1024

variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

theorem open_at_half (q : Share H m) (hc : ∀ n, Couple a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n))
    (hw : Tendsto w₀ atTop (𝓝 m))
    (hl : Tendsto (fun n => pathLaw a (d₀ n) (μ₀ n) (ν₀ n)) atTop (𝓝 (limitLaw R S)))
    (hε : ε ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) (ε/2)) (hf : ContinuousOn f (Icc 0 (1-ε))) :
    limitChance R S m (1-ε) r f ≤
      liminf (fun n => cutChance a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n) (1-ε) r f) atTop := by
  have hT := sub_nonneg.mpr hε.2
  have ht : 1-ε/2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hε.2],by linarith [hε.1]⟩
  have hv : tailMoment (1-ε/2) (good (1-ε) r f) (limitLaw R S) =
      ENNReal.ofReal ((1-(1-ε/2))*(limitChance R S m (1-ε) r f*m)) :=
    law_identity (limit_view R S q) hT hr.1 hf ⟨ht.1,ht.2.le⟩ (by linarith [hr.2])
  apply remove_scale (fun n => cutChance_mem (hc n) _ r f) (sub_pos.mpr ht.2) q.backed.pos hw
  have h₀ := tail_portmanteau hl (1-ε/2) (good_open hT hr.1 hf)
  simp only [weighted_cut (hc _) hε hr hf,hv] at h₀
  exact h₀

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.open_at_half

