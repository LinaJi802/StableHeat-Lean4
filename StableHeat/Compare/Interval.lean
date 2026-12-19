import StableHeat.Compare.Limit

/-! A positive probability of different masses propagates to positive integrated probability by right continuity. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


open Selection (finish)
variable {e : ℕ → ℝ}

lemma local_equality (R : Run a μ d) (S : Run a μ e) (w : Room a)
    (he : ∀ᵐ t ∂volume.restrict (Icc (1:ℝ) 3), R.state t w = S.state t w) :
    mass (R.state finish w) = mass (S.state finish w) := by
  have ht : 0 ≤ finish := by norm_num [finish]
  have hx := ((R.pathwise w).continuous_comp mass_cont).isRightContinuous finish
  have hy := ((S.pathwise w).continuous_comp mass_cont).isRightContinuous finish
  by_contra hn
  have hp : mass (R.state (max finish 0) w) - mass (S.state (max finish 0) w) ≠ 0 :=
    by rw [max_eq_left ht]; exact sub_ne_zero.mpr hn
  have hi : ∀ᶠ t in 𝓝[>] finish, mass (R.state (max t 0) w) - mass (S.state (max t 0) w) ≠ 0 :=
    (hx.sub hy).tendsto.eventually (eventually_ne_nhds hp)
  obtain ⟨t,ht',hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hi
  have hu : finish < min t 3 := lt_min ht' (by norm_num [finish])
  have h₁ : 1 ≤ finish := by norm_num [finish]
  have h₀ : volume (Ioc finish (min t 3)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp he))
    intro s hs
    refine fun h => ?_
    have hf := h ⟨h₁.trans hs.1.le,hs.2.trans (min_le_right ..)⟩
    have hg : mass (R.state (max s 0) w) - mass (S.state (max s 0) w) ≠ 0 :=
      hh ⟨hs.1,hs.2.trans (min_le_left ..)⟩
    apply hg
    rw [max_eq_left (ht.trans hs.1.le),hf,sub_self]
  rw [Real.volume_Ioc] at h₀
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)).ne' h₀

lemma integrated (R : Run a μ d) (S : Run a μ e)
    (hg : 0 < (Q a).real {w | mass (R.state finish w) ≠ mass (S.state finish w)}) :
    0 < ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
  let f := fun s => (Q a).real {w | R.state s w ≠ S.state s w}
  have hm := state_equal R.state_joint S.state_joint
  have hf : Measurable f := (measurable_measure_prodMk_right (μ := Q a) hm.compl).ennreal_toReal
  have hn : 0 ≤ f := fun _ => measureReal_nonneg
  have hi : Integrable f (volume.restrict (Icc (1:ℝ) 3)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn s)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine lt_of_le_of_ne (integral_nonneg hn) fun he => ?_
  have he' := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  have ha : ∀ᵐ w ∂Q a, ∀ᵐ s ∂volume.restrict (Icc (1:ℝ) 3), R.state s w = S.state s w := by
    refine (Measure.ae_ae_comm hm).mpr ?_
    filter_upwards [he'] with s hs
    exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs)
  refine hg.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr ?_)
  exact ae_iff.mp (ha.mono fun w hw => local_equality R S w hw)

end StableHeat.Joint
