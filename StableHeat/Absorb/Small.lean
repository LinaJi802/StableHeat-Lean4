import StableHeat.Absorb.Flux

/-! An integral absorption argument on a fixed fraction of the heat
interval. The total source itself bounds all earlier deficits when
the desired endpoint difference is positive. -/
noncomputable section
namespace StableHeat.Balance.Increment
open Set Real Filter Topology MeasureTheory
variable {D G J k e : ℝ → ℝ} {x d B : ℝ}

lemma absorb (b : Increment D G J) (hx : x ∈ Ioc (0:ℝ) 1)
    (hk : Budget (volume.restrict (Ioc 0 x)) k (1/2))
    (he : Budget (volume.restrict (Ioc 0 x)) e B)
    (hG : ∀ h ∈ Ioc 0 x, d ≤ G h) (hJ : ∀ h ∈ Ioc 0 x, J h ≤ k h*D h + e h) :
    d*x ≤ 2*B := by
  rcases le_or_gt d 0 with hd|hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd hx.1.le).trans
      (mul_nonneg (by norm_num) he.pos)
  have hu := Ioc_subset_Ioc (le_refl (0:ℝ)) hx.2
  have hi := b.full.mono_set hu
  have hj := b.input.mono_set hu
  let A := ∫ r in Ioc 0 x, J r
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] J :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => b.nn _ hr.1
  have hp : 0 ≤ A := integral_nonneg_of_ae hn
  have hv : ∀ h ∈ Ioc 0 x, D h ≤ A := by
    intro h hh
    have h₀ := Ioc_subset_Ioc (le_refl (0:ℝ)) hh.2
    have hm : 0 ≤ ∫ r in Ioc 0 h, G r := integral_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hd.le.trans (hG _ (h₀ hr)))
    refine (le_add_of_nonneg_right hm).trans ((b.primitive (hu hh)).trans_le ?_)
    exact setIntegral_mono_set hi hn (Eventually.of_forall h₀)
  have hs := (hk.scale hp).add he
  have hA : A ≤ A*(1/2)+B := by
    refine (integral_mono_ae hi hs.int ?_).trans hs.le
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hk.nn] with h hh h'
    refine (hJ h hh).trans (add_le_add ?_ le_rfl)
    rw [mul_comm (k h)]; exact mul_le_mul_of_nonneg_right (hv h hh) h'
  have hm := setIntegral_mono_on (integrable_const (μ := volume.restrict (Ioc 0 x)) d) hj
    measurableSet_Ioc hG
  rw [setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hx.1.le,smul_eq_mul] at hm
  have heq : D x + (∫ r in Ioc 0 x, G r) = A := b.primitive hx
  linarith only [heq,hm,hA,b.pos x hx]

end StableHeat.Balance.Increment
