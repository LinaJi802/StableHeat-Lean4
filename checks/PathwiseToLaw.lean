import checks.BoundaryAverage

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

lemma probability_liminf [IsProbabilityMeasure Q] {E : Set Ω} {A₀ : ℝ → Set Ω}
    (hh : ∀ᵐ w ∂Q, w ∈ E → ∀ᶠ r in 𝓝[>] (0:ℝ), w ∈ A₀ r) :
    Q.real E ≤ liminf (fun r => Q.real (A₀ r)) (𝓝[>] 0) := by
  let F : ℕ → Set Ω := fun n => {w | ∀ r ∈ Ioo (0:ℝ) (grid n), w ∈ A₀ r}
  have hm : Monotone F := by
    intro i j hij w hw r hr
    exact hw r ⟨hr.1,hr.2.trans_le (grid_anti hij)⟩
  have he : Q.real E ≤ Q.real (⋃ n, F n) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hh] with w hw h
    obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hw h)
    obtain ⟨n,hn⟩ := (Mix.grid_lim.eventually (gt_mem_nhds (show 0 < b from hb))).exists
    exact mem_iUnion.mpr ⟨n,fun r hr => hb' ⟨hr.1,hr.2.trans hn⟩⟩
  apply he.trans
  refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
    (tendsto_measure_iUnion_atTop (μ := Q) hm)) (.of_forall fun n => ?_)
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le
    (.of_forall fun _ => measureReal_le_one)).isCoboundedUnder_ge ?_
  filter_upwards [Ioo_mem_nhdsGT (grid_pos n)] with r hr
  exact measureReal_mono (fun w hw => hw r hr)

theorem limit_windows [IsProbabilityMeasure Q] (V : View P ℱ Q D m Z)
    (hT : T ∈ Ico (0:ℝ) 1) (hf : ContinuousOn f (Icc 0 T))
    (hp : ∀ s ∈ Icc 0 T, 0 < f s) (hm : MonotoneOn f (Icc 0 T)) :
    Q.real {w | ∀ s ∈ Icc 0 T, 2*f s ≤ D s w} ≤
      liminf (fun r => chance Q Z T r f) (𝓝[>] 0) := by
  apply probability_liminf
  filter_upwards [V.ac.ae_le V.agrees,V.backed.right] with w hw hr h
  exact eventual_good hT hf hp hm hw hr h

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.probability_liminf
#print axioms StableHeat.Cut.WindowLimit.limit_windows

