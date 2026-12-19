import checks.MomentMaximal
import StableHeat.Stay.Scales

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

namespace PinnedLaw
variable [IsProbabilityMeasure Q] (B : PinnedLaw Q ℱ X Y ξ)
include B


/-- Finite grids increasing to all checked rational times and the endpoint.
No prior measurability of an uncountable supremum is assumed. -/
lemma moment_maximal (ht : t ∈ Icc (0:ℝ) 1) (hc : 0 < c) :
    Likely Q (t/c) (fun w => ∀ q, moment2 X Y ξ (checkTime 0 t q) w ≤ c) := by
  classical
  let E (I : Finset ℚ) := ⋃ s ∈ I.image (checkTime 0 t), {w | c < monitored Q ℱ X Y ξ s w}
  have hi (I : Finset ℚ) : Q.real (E I) ≤ t/c := by
    have hh s (hs : s ∈ I.image (checkTime 0 t)) : s ∈ Icc 0 t := by
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hs
      exact check_mem ht.1 q
    exact (le_div_iff₀ hc).mpr ((B.finite_max ht c _ hh).trans
      ((setIntegral_le_integral (B.moments ht).1 (ae_of_all _ fun _ =>
        ENNReal.toReal_nonneg)).trans_eq (B.moments ht).2.1))
  have hm : Monotone E := by
    intro I J h ω hw
    obtain ⟨s,hr,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨s,Finset.image_mono _ h hr,hω⟩
  have he : Q.real (⋃ I, E I) ≤ t/c :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp
      (tendsto_measure_iUnion_atTop (μ := Q) hm)) (Eventually.of_forall hi)
  have hl : Likely Q (t/c) (fun w => ∀ q, monitored Q ℱ X Y ξ (checkTime 0 t q) w ≤ c) := by
    refine le_trans (measureReal_mono ?_) he
    intro ω hw
    obtain ⟨q,hq⟩ := not_forall.mp
      (show ¬ ∀ q, monitored Q ℱ X Y ξ (checkTime 0 t q) ω ≤ c from hw)
    exact mem_iUnion.mpr ⟨{q},mem_iUnion₂.mpr
      ⟨checkTime 0 t q,Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),lt_of_not_ge hq⟩⟩
  apply hl.lift
  have hf : ∀ᵐ w ∂Q, ∀ q, monitored Q ℱ X Y ξ (checkTime 0 t q) w =
      moment2 X Y ξ (checkTime 0 t q) w :=
    ae_all_iff.mpr fun q => B.monitored_eq (Icc_subset_Icc_right ht.2 (check_mem ht.1 q))
  filter_upwards [hf] with w hw h q
  exact (hw q) ▸ h q

open Cut

lemma one_radius {b : ℝ} (h : Timing C δ b) (hr : r ∈ Ioc (0:ℝ) 1) :
    Likely Q (512*b*r^δ) (fun w => ∀ q,
      moment2 X Y ξ (checkTime 0 (2*dwell b δ r) q) w ≤ r^2/256) := by
  have hu := hr.1
  refine (B.moment_maximal (h.window hr) (show 0 < r^2/256 by positivity)).weaken
    (le_of_eq ?_)
  rw [dwell,rpow_add hu,rpow_two]
  field_simp
  ring

theorem windows {b : ℝ} (h : Timing C δ b) (hC : 64 ≤ C) :
    Likely Q (1/10) (fun w => ∀ i q,
      moment2 X Y ξ (checkTime 0 (2*dwell b δ (grid i)) q) w ≤ (grid i)^2/256) := by
  refine Likely.weaken (likely_summable
    (E := fun i w => ∀ q, moment2 X Y ξ (checkTime 0 (2*dwell b δ (grid i)) q) w ≤
      (grid i)^2/256) ?_ ((Selection.grid_power h.delta).mul_left (8*C*b))) h.sum
  intro i
  refine (B.one_radius h (Mix.grid_mem i)).weaken ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC]) h.pos.le)
    (rpow_pos_of_pos (grid_pos _) _).le

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.moment_maximal
#print axioms StableHeat.Growth.PinnedLaw.one_radius
#print axioms StableHeat.Growth.PinnedLaw.windows

