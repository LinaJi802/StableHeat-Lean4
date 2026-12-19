import StableHeat.Heat.Scaling

/-!
# Positive-time trajectories in the backward heat kernel

We compare a mild solution with smooth functions without assuming spatial
regularity of the mild solution. For each terminal pair the transported
function is absolutely continuous on compact positive time intervals.
-/
noncomputable section
namespace StableHeat.Heat
open Real Set Filter MeasureTheory Topology

structure Strip (u : SpaceTime) : Prop where
  bb : ∀ t > 0, BB (u t)
  bound : ∀ s T : ℝ, 0 < s → s ≤ T → ∃ C ≥ 0, ∀ r ∈ Icc s T, ∀ x, |u r x| ≤ C

structure Trajectory (u F : SpaceTime) : Prop extends Strip u where
  source : ∀ t > 0, BB (F t)
  ac : ∀ {s t : ℝ}, 0 < s → s ≤ t → ∀ x, AbsolutelyContinuousOnInterval (back u t x) s t
  diff : ∀ {s t : ℝ}, 0 < s → s ≤ t → ∀ x,
    ∀ᵐ r ∂volume.restrict (Ioo s t), HasDerivAt (back u t x) (back F t x r) r

variable {u v Q F G : SpaceTime} {a t s r T : ℝ}

lemma Within.strip (h : Within Q u) (hQ : Free Q) : Strip u := by
  refine ⟨fun _ ht => h.bb hQ ht,fun s T hs _ => ?_⟩
  obtain ⟨C,hC,hb⟩ := hQ.growth
  refine ⟨C * size s,mul_nonneg hC (size_pos _).le,fun r hr x => ?_⟩
  have hp := hs.trans_le hr.1
  rw [abs_of_nonneg (h.nn _ hp _)]
  refine (h.le _ hp _).trans ((hb _ hp _).trans ?_)
  unfold size
  gcongr
  exact hr.1

theorem Mild.trajectory (h : Mild a Q u) (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) :
    Trajectory u (reaction a u) := by
  obtain ⟨c,H⟩ := exists_cap ha hQ
  have hF := H.negative h.within
  have hk := k_rate H.pos
  refine ⟨h.within.strip hQ,fun _ ht => hF.bb hQ ht,?_,?_⟩
  · intro s t hs hst x
    have hi := hF.back_interval hQ hk (hs.trans_le hst) x
    have hc : AbsolutelyContinuousOnInterval (fun _ => Q t x) 0 t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have hp := hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
    apply (hp.mono (uIcc_subset_uIcc_right (mem_uIcc_of_le hs.le hst))).congr
    rw [uIcc_of_le hst]
    exact fun r hr => (h.eqn.transport hQ hF hk (hs.trans_le hr.1) hr.2 _).symm
  · intro s t hs hst x
    have hi := hF.back_interval hQ hk (hs.trans_le hst) x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr hd
    have hd' := (hd (mem_uIcc_of_le (hs.trans hr.1).le hr.2.le) 0 (by simp)).const_add (Q t x)
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact h.eqn.transport hQ hF hk (hs.trans hz.1) hz.2.le _

namespace Trajectory

lemma back_sub (h : Strip u) (k : Strip v) (hr : 0 < r) (t x) :
    back (fun s y => u s y - v s y) t x r = back u t x r - back v t x r :=
  P_sub (h.bb _ hr) (k.bb _ hr) _ _

theorem sub (h : Trajectory u F) (k : Trajectory v G) :
    Trajectory (fun r y => u r y-v r y) (fun r y => F r y - G r y) := by
  refine ⟨⟨fun _ hr => (h.bb _ hr).sub (k.bb _ hr),?_⟩,fun _ hr =>
    (h.source _ hr).sub (k.source _ hr),?_,?_⟩
  · intro s T hs hst
    obtain ⟨C,hC,hc⟩ := h.bound s T hs hst
    obtain ⟨D,hD,hd⟩ := k.bound s T hs hst
    exact ⟨C+D,add_nonneg hC hD,fun r hr y =>
      (abs_sub _ _).trans (add_le_add (hc _ hr _) (hd _ hr _))⟩
  · intro s t hs hst x
    apply ((h.ac hs hst x).sub (k.ac hs hst x)).congr
    rw [uIcc_of_le hst]
    exact fun _ hr => (back_sub h.toStrip k.toStrip (hs.trans_le hr.1) t x).symm
  · intro s t hs hst x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h.diff hs hst x,k.diff hs hst x]
      with r hr h₁ h₂
    have hp := hs.trans hr.1
    apply ((h₁.sub h₂).congr_of_eventuallyEq ?_).congr_deriv
    · exact (P_sub (h.source _ hp) (k.source _ hp) (t-r) x).symm
    · filter_upwards [lt_mem_nhds hp] with z hz
      exact back_sub h.toStrip k.toStrip hz _ _

end Trajectory
end StableHeat.Heat
