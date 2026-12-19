import StableHeat.Low.Times

/-! On comparable scales, the integrable density is multiplied by H.
All applications of the finite-density equality are almost everywhere. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
open scoped ENNReal
variable {a τ H L b h ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma cut_large (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (hH : 0 < H) (hb : 0 < b) (hh : b*H ≤ h) :
    (atH a hL H).B ≤ L/b^γ a*h^γ a := by
  rw [B,atH_δ _ _ hH,atH_L,div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hb _),mul_assoc,
    mul_comm (H^γ a),← mul_rpow hb.le hH.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_pos hb hH).le hh (gamma_pos ha).le)
    (zero_le_one.trans hL)

lemma comparable (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (E : Ground a)
    {d : ℝ → ℝ} (hd : ∀ r, 0 ≤ d r)
    (hI : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), I θ P τ T E u v r = ENNReal.ofReal (r*d r)) :
    ∃ C > 0, ∀ H ∈ Ioc (0:ℝ) 1, ∀ᵐ r ∂volume.restrict (Ioc (b*H) H),
      window θ T P τ a hL u v H r ≤ ε+C*H*d r := by
  have hk : 1 ≤ L/b^γ a := (one_le_div (rpow_pos_of_pos hb.1 _)).mpr
    ((rpow_le_one hb.1.le hb.2 (gamma_pos ha).le).trans hL)
  have hp := zero_lt_one.trans_le hL
  let A := (2*L)^(a-1)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,hc⟩ := Both.averaged θ T hx hy ha E hτ hk (div_pos he hA)
  refine ⟨A*C,mul_pos hA hC,fun r hr => ?_⟩
  have hb₀ := mul_pos hb.1 hr.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hb₀.le hr.2) hI,
    ae_restrict_mem measurableSet_Ioc] with s hs ht
  have h₀ := hb₀.trans ht.1
  have hh := sharp_average (atH a hL r) θ T hx hy ha hτ.le h₀ (ht.2.trans hr.2) hl
    (cut_large ha hL hr.1 hb.1 ht.1.le)
  have hw := hh.trans (mul_le_mul_right (hc s h₀) _)
  rw [atH_L,hs,← ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_add (div_pos he hA).le
      (mul_nonneg hC.le (mul_nonneg h₀.le (hd _))),← ENNReal.ofReal_mul hA.le] at hw
  refine (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ε+A*C*r*d s from
    add_nonneg he.le (mul_nonneg (mul_pos (mul_pos hA hC) hr.1).le (hd _)))).mp
    (hw.trans (ENNReal.ofReal_le_ofReal ?_))
  change A*(ε/A+C*(s*d s)) ≤ _
  rw [mul_add,mul_div_cancel₀ _ hA.ne',← mul_assoc,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 (mul_pos hA hC).le) (hd s))

end StableHeat.Jump.Tune
