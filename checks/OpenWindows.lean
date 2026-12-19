import checks.UniformAverageLemma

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

theorem good_iff (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T)) :
    u ∈ good T r f ↔ ∀ s ∈ Icc (0:ℝ) T, 3/2*f s < avg r u s := by
  obtain ⟨s,hs,he,hb⟩ := margin_attained hT hr hf u
  change 0 < margin T r f u ↔ _
  exact ⟨fun h t ht => sub_pos.mp (h.trans_le (hb t ht)),
    fun h => he.symm ▸ sub_pos.mpr (h s hs)⟩

lemma margin_lipschitz (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T)) :
    LipschitzWith (Real.toNNReal (1/r)) (margin T r f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hl (u v : Timeline 1) : margin T r f u - margin T r f v ≤ dist u v/r := by
    obtain ⟨s,hs,he,_⟩ := margin_attained hT hr hf v
    obtain ⟨_,_,_,hb⟩ := margin_attained hT hr hf u
    have hw := (ContinuousMap.dist_apply_le_dist (f := averageMap T hr u)
      (g := averageMap T hr v) ⟨s,hs⟩).trans ((averageMap_lipschitz T hr).dist_le_mul u v)
    rw [Real.coe_toNNReal _ (by positivity),one_div,inv_mul_eq_div,Real.dist_eq] at hw
    change |avg r u s - avg r v s| ≤ dist u v/r at hw
    linarith [(abs_le.mp hw).2,hb s hs]
  intro u v
  rw [Real.coe_toNNReal _ (by positivity),one_div,inv_mul_eq_div,Real.dist_eq]
  have hv := hl v u
  rw [dist_comm] at hv
  exact abs_le.mpr ⟨by linarith,hl u v⟩

theorem good_open (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T)) :
    IsOpen (good T r f) :=
  isOpen_lt continuous_const (margin_lipschitz hT hr hf).continuous

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.good_iff
#print axioms StableHeat.Cut.WindowLimit.margin_lipschitz
#print axioms StableHeat.Cut.WindowLimit.good_open

