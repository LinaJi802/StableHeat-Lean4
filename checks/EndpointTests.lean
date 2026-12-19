import checks.ProductAverage

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The measures are tested directly at the moving window endpoints.
This avoids using a density identity at the two endpoint times. -/

structure WeightBounds (a δ C D : ℝ) : Prop where
  rate : 0 < C
  roof : 0 < D
  entry : ∀ b > exp 1, ∀ A ≥ 0, ∀ x, enlarged a b δ (period δ b) x ≤ D*guardTest a A x
  drift : ∀ b > exp 1, ∀ t ≥ 0, ∀ r > 0, ∀ x, ∀ f g, Scene f g →
    let V := infiniteTest a r x
    let W := moving a b δ t r x
    let z := spread V f g
    0 < z → -(lossRate a C b t)*hValue V W g ≤ hDrift a (8/9) z r V W f g

theorem weight_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ C D, WeightBounds a δ C D := by
  obtain ⟨C,hc,h⟩ := gh ha hd
  obtain ⟨_,_,D,hD,he⟩ := gw ha hd
  exact ⟨C,D,hc,hD,fun b hb => (he b hb).1,
    fun b hb t ht r hr x f g S hz => (h b hb t ht r hr x f g S hz).2.1⟩

def quotientValue (a b δ t r x : ℝ) (μ : State) :=
  exp (-(eval μ (moving a b δ t r x) - eval μ (infiniteTest a r x)))

lemma broad_data (hd : 0 < δ) : Data (broad δ) := by
  rw [broad_halo]
  exact ⟨halo_bb (by positivity),fun _ => (halo_pos _ _).le⟩

lemma enlarged_zero (a b δ : ℝ) : enlarged a b δ 0 = plusTest a b δ := by
  funext y
  simp [enlarged]

lemma quotient_end (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hr : 0 < r) (b x μ) :
    quotientValue a b δ 0 r x μ = exp (-(b * eval μ (zoom a r x (broad δ)))) := by
  have he : moving a b δ 0 r x = fun y =>
      infiniteTest a r x y + b * zoom a r x (broad δ) y := by
    funext y
    rw [moving,enlarged_zero]
    unfold zoom infiniteTest coord plusTest
    ring
  have hm := (zoom_bb (broad_data hd).toBB a r x).scale b
  rw [quotientValue,he,eval_add μ (infinite_data ha hr x).toBB hm,eval_scale,add_sub_cancel_left]

lemma quotient_range (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hb : 0 < b)
    (ht : 0 ≤ t) (hr : 0 < r) (x μ) : quotientValue a b δ t r x μ ∈ Icc 0 1 := by
  have hu (y) : infiniteTest a r x y ≤ moving a b δ t r x y :=
    mul_le_mul_of_nonneg_left (enlarged_ge ha hb.le hd ht _) (rpow_nonneg hr.le _)
  have hi := zoom_data (enlarged_data ha hb hd t) hr a x
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr
    (integral_mono (infinite_data ha hr x).integrable hi.integrable hu)))⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.weight_bounds
#print axioms StableHeat.Growth.Sampling.quotient_end
#print axioms StableHeat.Growth.Sampling.quotient_range

