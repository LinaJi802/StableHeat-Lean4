import checks.TrialPotentialTerm

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

/-- Positivity on one neighbourhood suffices. No global continuity is
required of the product with a trial potential. -/
lemma gaussian_pos (hi : Integrable f m) (hn : ∀ t, 0 ≤ f t) (hx : ∀ᶠ t in 𝓝 x, 0 < f t) :
    0 < ∫ t, f t ∂m := by
  rw [gaussian_integral]
  refine mul_pos Z_pos ((integral_pos_iff_support_of_nonneg
    (fun t => mul_nonneg (weight_pos _).le (hn t)) (gaussian_integrable.mp hi)).mpr
      (Measure.measure_pos_of_mem_nhds _ (x := x) ?_))
  exact mem_of_superset hx (fun t ht => mem_support.mpr (mul_pos (weight_pos t) ht).ne')

namespace Patch
variable (p : Patch)

lemma positive_near :
    ∀ᶠ x in 𝓝 (0:ℝ), |x| < p.b ∧ 0 < p.test x := by
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), |x| < p.b :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using p.hb))
  have h : ContinuousAt (fun x => p.g |x|) 0 := by
    have hc := p.eqn.continuous 0 ⟨le_rfl,p.hb.le⟩
    have ht : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝[Icc 0 p.b] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,hs.mono fun x hx => ⟨abs_nonneg x,hx.le⟩⟩
      simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ))
    simpa [ContinuousAt,Function.comp_def] using (Tendsto.comp hc ht)
  have h₀ : (0:ℝ) < p.g |0| := by rw [abs_zero,p.g₀]; norm_num
  filter_upwards [hs,h.eventually (lt_mem_nhds h₀)] with x hx ht
  exact ⟨hx,by rw [test,ite_eq_left hx.le]; exact ht⟩

lemma sq_positive : 0 < normSq p.test := by
  exact gaussian_pos (StableHeat.Gap.square_int p.test_mem) (fun _ => sq_nonneg _)
    (p.positive_near.mono fun _ h => pow_pos h.2 2)

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.gaussian_pos
#print axioms Manuscript.Enclosure.Patch.positive_near
#print axioms Manuscript.Enclosure.Patch.sq_positive
