import checks.WindowAverage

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

def averageMap (T : ℝ) (hr : 0 < r) (u : Timeline 1) : C(Icc (0:ℝ) T, ℝ) :=
  ⟨fun s => avg r u s, (avg_cont hr u).comp continuous_subtypeVal⟩

lemma averageMap_lipschitz (T) (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (1/r)) (averageMap T hr) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal _ (by positivity),one_div,inv_mul_eq_div]
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  rw [Real.dist_eq]
  exact avg_bound hr u v _

def margin (T r : ℝ) (f : ℝ → ℝ) (u : Timeline 1) :=
  ⨅ s : Icc (0:ℝ) T, avg r u s - 3/2*f s

def good (T r : ℝ) (f : ℝ → ℝ) := {u : Timeline 1 | 0 < margin T r f u}

lemma margin_attained (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T))
    (u : Timeline 1) :
    ∃ s ∈ Icc (0:ℝ) T, margin T r f u = avg r u s - 3/2*f s ∧
      ∀ t ∈ Icc (0:ℝ) T, margin T r f u ≤ avg r u t - 3/2*f t := by
  let F := fun s => avg r u s - 3/2*f s
  have hc : ContinuousOn F (Icc 0 T) :=
    (avg_cont hr u).continuousOn.sub (continuousOn_const.mul hf)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hc
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨s,hs⟩⟩
  have hl (t : Icc (0:ℝ) T) : F s ≤ F t := hmin t.property
  have he : margin T r f u = F s := le_antisymm
    (ciInf_le (f := fun t : Icc (0:ℝ) T => F t) ⟨F s,forall_mem_range.mpr hl⟩ ⟨s,hs⟩)
    (le_ciInf hl)
  exact ⟨s,hs,he,fun t ht => he.le.trans (hmin ht)⟩

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.averageMap_lipschitz
#print axioms StableHeat.Cut.WindowLimit.margin_attained

