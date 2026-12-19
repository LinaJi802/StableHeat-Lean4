import checks.ProfileFluxEnds

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

variable (P : StableHeat.Profile a)

theorem flux_by_sign (hx : 0 ≤ x) : 0 ≤ P.flux x := by
  have hc : Continuous P.flux :=
    continuous_iff_continuousAt.mpr fun x => (P.dflux x).continuousAt
  obtain ⟨he,hl⟩ := flux_endpoints P
  rcases le_or_gt (deriv P.flux x) 0 with h|h
  · refine le_of_tendsto hl ((eventually_ge_atTop x).mono fun y hy => ?_)
    refine neg_le_neg_iff.mp (inc_of_hasDeriv (f := fun z => -P.flux z) hy hc.neg.continuousOn ?_)
    intro t ht
    have hn := sign_switch P hx ht.1.le h
    rw [(P.dflux t).deriv] at hn
    exact ⟨_,(P.dflux t).neg,neg_nonneg.mpr hn⟩
  rw [← he]
  refine inc_of_hasDeriv hx hc.continuousOn ?_
  intro t ht
  have hn : 0 < deriv P.flux t := lt_of_not_ge fun hz => h.not_ge
    (sign_switch P ht.1.le ht.2.le hz)
  rw [(P.dflux t).deriv] at hn
  exact ⟨_,P.dflux t,hn.le⟩

lemma strip_by_sign (hx : 0 ≤ x) : P.U x ∈ Icc 0 x := by
  have hp := P.pos x
  have he : P.U x = P.flux x / P.F x := by
    unfold StableHeat.Profile.U StableHeat.Profile.flux
    field_simp
    ring
  refine ⟨he.symm ▸ div_nonneg (flux_by_sign P hx) hp.le,?_⟩
  rcases hx.eq_or_lt with h|h
  · rw [← h,P.U_zero]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (D_nonpositive P h) hp.le)

lemma barrier_speed (ha : 19/10 < a) (hx : 10 ≤ x) (he : P.U x = x/2) :
    1/2 < deriv P.U x := by
  have h : 2/(a-1) < 3 := (div_lt_iff₀ (by linarith : 0 < a-1)).mpr (by linarith)
  rw [(P.dU x).deriv,he]
  nlinarith only [h,P.w_pos x,hx]

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.flux_by_sign
#print axioms Manuscript.Enclosure.strip_by_sign
#print axioms Manuscript.Enclosure.barrier_speed
