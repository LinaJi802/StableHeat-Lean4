import checks.WindowPortmanteau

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

lemma window_lower (hu : ⇑u =ᵐ[spanTime 1] g) (hs : 0 ≤ s) (hr : 0 < r) (ht : s+r ≤ 1)
    (hl : ∀ t ∈ Ioc s (s+r), c ≤ g t) : c ≤ avg r u s := by
  have hi : Integrable g (volume.restrict (Ioc s (s+r))) :=
    ((L1.integrable_coeFn u).congr hu).mono_measure
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc hs ht))
  have he : (∫ _ in Ioc s (s+r), c) ≤ ∫ t in Ioc s (s+r), g t := by
    apply integral_mono_ae (integrable_const c) hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hl t ht
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : s ≤ s+r),smul_eq_mul] at he
  rw [avg,window_eq hu hs ht,le_div_iff₀ hr]
  linarith

theorem eventual_good (hT : T ∈ Ico (0:ℝ) 1) (hf : ContinuousOn f (Icc 0 T))
    (hp : ∀ s ∈ Icc 0 T, 0 < f s) (hm : MonotoneOn f (Icc 0 T))
    (hu : ⇑u =ᵐ[spanTime 1] g) (hc : IsRightContinuous (fun t => g (max t 0)))
    (h : ∀ s ∈ Icc 0 T, 2*f s ≤ g s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), u ∈ good T r f := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT.1,le_rfl⟩
  have hx : 7/4*f T < g (max T 0) := by
    rw [max_eq_left hT.1]
    linarith [hp T ht,h T ht]
  obtain ⟨b,hb,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hc T).tendsto.eventually (lt_mem_nhds hx))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr (show T < b from hb))),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hT.2))] with r hr hh hr'
  change 0 < r at hr
  change r < b-T at hh
  change r < 1-T at hr'
  rw [good_iff hT.1 hr hf]
  intro s hs
  refine lt_of_lt_of_le (show 3/2*f s < 7/4*f s by linarith [hp s hs])
    (window_lower hu hs.1 hr (by linarith [hs.2]) ?_)
  intro t htt
  rcases le_or_gt t T with ht'|ht'
  · have hy : t ∈ Icc 0 T := ⟨hs.1.trans htt.1.le,ht'⟩
    linarith [h t hy,hm hs hy htt.1.le,hp t hy]
  · have he : 7/4*f T < g (max t 0) := hd (show t ∈ Ioo T b from
      ⟨ht',by linarith [htt.2,hs.2]⟩)
    rw [max_eq_left (hT.1.trans ht'.le)] at he
    linarith [hm hs ht hs.2]

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.window_lower
#print axioms StableHeat.Cut.WindowLimit.eventual_good

