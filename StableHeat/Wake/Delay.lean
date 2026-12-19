import StableHeat.Wake.Flow

/-! A delayed solution is a trajectory on each closed interval after its starting time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


def delay (h : ℝ) (U : SpaceTime) : SpaceTime := fun t => U (t-h)
lemma back_delay (h t x : ℝ) (U : SpaceTime) :
    back (delay h U) t x = fun r => back U (t-h) x (r-h) := by
  ext r; simp [back,delay]

lemma delay_segment (H : Trajectory U V₁) (hs : h < s) (hT : s ≤ T) :
    Segment s T (delay h U) (delay h V₁) := by
  obtain ⟨C,hc,hC⟩ := H.bound (s-h) (T-h) (sub_pos.mpr hs) (sub_le_sub_right hT _)
  have hi {b t : ℝ} (hb : s ≤ b) (ht : b ≤ t) (x : ℝ) :
      IntervalIntegrable (back (delay h V₁) t x) volume b t := by
    rw [back_delay]
    have hh := H.back_integrable (sub_pos.mpr (hs.trans_le hb)) (sub_le_sub_right ht h) x
    simpa only [sub_add_cancel] using hh.comp_sub_right h
  have he {b t r : ℝ} (hb : s ≤ b) (hr : r ∈ Icc b t) (x : ℝ) :
      (∫ i in b..r, back (delay h V₁) t x i) =
        back (delay h U) t x r - back (delay h U) t x b := by
    rw [back_delay,back_delay,intervalIntegral.integral_comp_sub_right]
    exact H.increment (sub_pos.mpr (hs.trans_le hb))
      ⟨sub_le_sub_right hr.1 _,sub_le_sub_right hr.2 _⟩ _
  refine ⟨fun _ hr => H.bb _ (sub_pos.mpr (hs.trans_le hr.1)),
    ⟨C,hc,fun _ hr => hC _ ⟨sub_le_sub_right hr.1 _,sub_le_sub_right hr.2 _⟩⟩,
    fun _ hr => H.source _ (sub_pos.mpr (hs.trans_le hr.1)),?_,?_⟩
  · intro b t hb ht _ x
    have hh : AbsolutelyContinuousOnInterval (fun _ => back (delay h U) t x b) b t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    apply (((hi hb ht x).absolutelyContinuousOnInterval_intervalIntegral
      (c := b) (by simp)).add hh).congr
    rw [uIcc_of_le ht]
    exact fun r hr => by simp only [Pi.add_apply,he hb hr x,sub_add_cancel]
  · intro b t hb ht _ x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hi hb ht x).ae_hasDerivAt_integral] with r hr hd
    apply ((hd (mem_uIcc_of_le hr.1.le hr.2.le) b (by simp)).add_const
      (back (delay h U) t x b)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact (sub_add_cancel _ _).symm.trans (congrArg (· + back (delay h U) t x b)
      (he hb (Ioo_subset_Icc_self hz) _).symm)

end StableHeat.Growth
