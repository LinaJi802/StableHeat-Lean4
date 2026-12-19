import checks.NormalizeTilt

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

variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

def cutChance (a d μ ν m) (T r : ℝ) (f : ℝ → ℝ) :=
  chance (biased a d μ ν m) (cutMass a d μ ν) T r f

def limitChance (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀) (m T r : ℝ) (f : ℝ → ℝ) :=
  chance (target R S m) (diffTotal R.field S.field) T r f

lemma cutChance_mem (H : Couple a d μ ν m) (T r f) :
    cutChance a d μ ν m T r f ∈ Icc (0:ℝ) 1 := by
  let _ := H.prob
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem open_lower (q : Share H m) (hc : ∀ n, Couple a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n))
    (hw : Tendsto w₀ atTop (𝓝 m))
    (hl : Tendsto (fun n => pathLaw a (d₀ n) (μ₀ n) (ν₀ n)) atTop (𝓝 (limitLaw R S)))
    (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T))
    (hh : h ∈ Ico (0:ℝ) 1) (ht : T+r ≤ h) :
    limitChance R S m T r f ≤
      liminf (fun n => cutChance a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n) T r f) atTop := by
  have h' : h ∈ Icc (0:ℝ) 1 := ⟨hh.1,hh.2.le⟩
  have he (n) : tailMoment h (good T r f) (pathLaw a (d₀ n) (μ₀ n) (ν₀ n)) =
      ENNReal.ofReal ((1-h)*(cutChance a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n) T r f*w₀ n)) :=
    law_identity (cut_view (hc n)) hT hr hf h' ht
  have hv : tailMoment h (good T r f) (limitLaw R S) =
      ENNReal.ofReal ((1-h)*(limitChance R S m T r f*m)) :=
    law_identity (limit_view R S q) hT hr hf h' ht
  apply remove_scale (fun n => cutChance_mem (hc n) T r f) (sub_pos.mpr hh.2) q.backed.pos hw
  have h₀ := tail_portmanteau hl h (good_open hT hr hf)
  simp only [he,hv] at h₀
  exact h₀

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.cutChance_mem
#print axioms StableHeat.Cut.WindowLimit.open_lower

