import StableHeat.Rectangles.Tail

/-! Small values on arbitrary compact rectangles of positive time.
The lower bound holds even on a fixed relative subinterval. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R τ : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

omit m in
lemma band_subset (u : Density Ω) (t x) (hb : 0 < b) (hd : 0 < d)
    (hε : 0 < ε) (e : ε^γ a = b/d) :
    band a ε c d u t x ⊆ {w | u t w x ∈ Icc (c/d*b) b} := by
  intro w hw
  change c ≤ pulse a ε * u t w x ∧ pulse a ε * u t w x ≤ d at hw
  rw [pulse,rpow_neg hε.le,e] at hw
  constructor
  · rw [show c/d*b = b/d*c by ring]
    exact (le_inv_mul_iff₀ (div_pos hb hd)).mp hw.1
  · exact ((inv_mul_le_iff₀ (div_pos hb hd)).mp hw.2).trans_eq (div_mul_cancel₀ b hd.ne')

theorem small_values (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ k > 0, ∃ K > 0, ∃ b₀ > 0,
      ∀ᵐ z ∂spacetime, z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ b ∈ Ioc (0:ℝ) b₀,
      k*b^q a (Lambda a) ≤ P.real {w | u z.1 w z.2 ∈ Icc (θ*b) b} ∧
      P.real {w | 0 < u z.1 w z.2 ∧ u z.1 w z.2 ≤ b} ≤ K*b^q a (Lambda a) := by
  obtain ⟨c,hc,k,hk,hl⟩ := band_on_box S ha hμ hτ hT D
  obtain ⟨K,hK,hu⟩ := S.small_density ha hτ
  let d := 16/c
  have hc' := hc.1
  have hd : 0 < d := by unfold d; positivity
  have hcd : c < d := by
    unfold d
    rw [lt_div_iff₀ hc']
    nlinarith [hc.2]
  have hm := lt_min zero_lt_one hτ
  refine ⟨c/d,⟨div_pos hc' hd,(div_lt_one hd).mpr hcd⟩,k/d^q a (Lambda a),
    by positivity,K,hK,d*(min 1 τ)^γ a,by positivity,?_⟩
  filter_upwards [S.density_point,hu] with z hz h t x b hb
  refine ⟨?_,h t.1 b hb.1⟩
  let ε := (b/d)^(γ a)⁻¹
  have hg := gamma_pos ha
  have hb' := hb.1
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε^γ a = b/d := rpow_inv_rpow (div_pos hb' hd).le hg.ne'
  have hε' : ε ≤ min 1 τ := by
    apply (rpow_le_rpow_iff hε.le hm.le hg).mp
    rw [he,div_le_iff₀ hd,mul_comm]
    exact hb.2
  refine le_trans ?_ ((hl _ t _ x hz ε ⟨hε,hε'⟩).trans
    (measureReal_mono (band_subset u _ _ hb' hd hε he)))
  rw [← gamma_q ha,rpow_mul hε.le,he,div_rpow hb'.le hd.le]
  exact le_of_eq (by ring)

end StableHeat.Mix
