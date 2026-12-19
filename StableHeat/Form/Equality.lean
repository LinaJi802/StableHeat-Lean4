import StableHeat.Form.Transform

/-! Equality cases of the Gaussian ground state transform. -/
noncomputable section
namespace StableHeat.Shooting.Ground
open Set Filter Topology Real MeasureTheory Form
variable {V f v : ℝ → ℝ} {l : ℝ} (G : Ground V l)

lemma equality_ae (hV : Bounded V) (he : Function.Even V)
    (hf : LocalAC f) (hd : ∀ᵐ x, HasDerivAt f (v x) x)
    (hi : Integrable (excess V l f v)) (hz : (∫ x, excess V l f v x) = 0) :
    ∀ᵐ x, v x = G.U x * f x := by
  have hs (n : ℕ) : ∀ᵐ x, x ∈ Ioc (-(n:ℝ)) n → G.remainder f v x = 0 := by
    have h := G.remainder_le hV he hf hd hi (Nat.cast_nonneg n)
    rw [hz] at h
    have e := h.antisymm (intervalIntegral.integral_nonneg (by linarith)
      fun x _ => G.remainder_nonneg f v x)
    have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (G.remainder_nonneg f v)) (G.integrated hV he hf hd hi
        (Nat.cast_nonneg n)).1).mp e
    filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)).mp hae]
      with x hx hxn
    exact hx (Or.inl hxn)
  filter_upwards [ae_all_iff.mpr hs] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  have h := hx n ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  unfold remainder at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left
    (mul_pos (by norm_num) (weight_pos x)).ne'))

lemma proportional (hf : LocalAC f) (hd : ∀ᵐ x, HasDerivAt f (G.U x * f x) x) :
    ∀ x, f x = f 0 * G.ψ x := by
  have smooth : ContDiff ℝ 1 G.ψ := contDiff_one_iff_deriv.mpr
    ⟨fun x => (G.dψ x).differentiableAt,by
      rw [show deriv G.ψ = G.D from funext fun x => (G.dψ x).deriv]
      exact G.D_cont⟩
  have hinv : ContDiff ℝ 1 (fun x => (G.ψ x)⁻¹) := smooth.inv fun x => (G.ψ_pos x).ne'
  intro x
  have h := (hf |x| (abs_nonneg _)).fun_mul hinv.contDiffOn.absolutelyContinuousOnInterval
  have eq : ∀ᵐ y, y ∈ uIcc (-|x|) |x| → HasDerivAt (fun r => f r * (G.ψ r)⁻¹) 0 y := by
    filter_upwards [hd] with y hy _
    apply (hy.mul ((G.dψ y).inv (G.ψ_pos y).ne')).congr_deriv
    rw [G.D_eq,Pi.inv_apply]
    have hn := (G.ψ_pos y).ne'
    field_simp
    ring
  obtain ⟨c,hc⟩ := h.const_of_ae_hasDerivAt_zero eq
  rw [uIcc_of_le (by linarith [abs_nonneg x])] at hc
  have h0 := hc 0 ⟨neg_nonpos.mpr (abs_nonneg x),abs_nonneg x⟩
  simp only [ψ_zero,inv_one,mul_one] at h0
  have hx := hc x ⟨neg_abs_le x,le_abs_self x⟩
  rw [← h0] at hx
  exact (div_eq_iff (G.ψ_pos x).ne').mp (by simpa only [div_eq_mul_inv] using hx)

lemma extremal (hV : Bounded V) (he : Function.Even V) :
    (∫ x, excess V l G.ψ G.D x) = 0 := by
  have hf := ac_C1 G.dψ G.D_cont
  have hd : ∀ᵐ x, HasDerivAt G.ψ (G.D x) x := .of_forall G.dψ
  have hi := excess_int hV l G.sobolev.f_mem G.sobolev.v_mem
  refine le_antisymm ?_ (G.lower_bound hV he hf hd hi)
  by_contra! hp
  let b := (∫ x, excess V l G.ψ G.D x) / 2
  have hb : 0 < b := half_pos hp
  have ht := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hp)))
  have hbound (x) (hx : max R 0 ≤ x) : b ≤ energy G.ψ G.D x := by
    obtain ⟨hxr,hx0⟩ := max_le_iff.mp hx
    have h : b < ∫ t in (-x)..x, excess V l G.ψ G.D t := hR x hxr
    rw [(G.integrated hV he hf hd hi hx0).2] at h
    have er : G.remainder G.ψ G.D = fun _ => 0 := by
      ext y
      simp [remainder,G.D_eq y]
    rw [er,intervalIntegral.integral_zero,zero_add] at h
    apply h.le.trans
    simp only [boundary,energy,weight,G.ψ_even x,G.U_odd x,neg_sq,G.D_eq]
    have hh := mul_nonneg (exp_pos (-(x^2)/2)).le
      (sq_nonneg (G.ψ x - G.U x*G.ψ x))
    have hh' := mul_nonneg (exp_pos (-(x^2)/2)).le (sq_nonneg (G.ψ x + G.U x*G.ψ x))
    linarith
  have hconst : IntegrableOn (fun _ => b) (Ici (max R 0)) := by
    refine G.full_energy.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs,abs_of_pos hb]
    exact hbound x hx
  simpa [Real.volume_Ici,hb.ne'] using ((integrableOn_const_iff (by finiteness)).mp hconst)

end StableHeat.Shooting.Ground
