import StableHeat.Factor.Integrable

/-! A Feynman–Kac product formula at deterministic endpoints, without a stochastic representation for the multiplier. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


structure Multiplier (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ)
    (B B' : Ω × ℝ → ℝ) : Prop where
  meas : Measurable B
  read : ∀ r ∈ Icc s t, Measurable[ℱ r] (fun ω => B (ω,r))
  rate : ∀ r ∈ Icc s t, Measurable[ℱ r] (fun ω => B' (ω,r))
  bound : ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ r ∈ Icc s t, |B (ω,r)| ≤ C
  variation : ∃ C, Variation P s t B' C
  evolve : ∀ᵐ ω ∂P, Scalar s t (fun r => B (ω,r)) (fun r => B' (ω,r))

def payout (B : Ω × ℝ → ℝ) (U : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) := B (ω,t) * U t ω
def earning (B B' V W : Ω × ℝ → ℝ) (w : Ω × ℝ) := B' w * V w + B w * W w

namespace Multiplier

omit [IsProbabilityMeasure P] in
lemma mul_int (h : Multiplier P ℱ s t B B') (hi : Integrable W (clock P s t)) :
    Integrable (B*W) (clock P s t) := by
  obtain ⟨_,_,hb⟩ := h.bound
  exact bounded_mul hi h.meas (by
    filter_upwards [clock_event hb s t,clock_time P s t] with w hw hr
    exact hw _ (Ioc_subset_Icc_self hr))

omit [IsProbabilityMeasure P] in
lemma pay_int (h : Multiplier P ℱ s t B B') (hr : r ∈ Icc s t)
    {f : Ω → ℝ} (hi : Integrable f P) : Integrable (fun ω => B (ω,r)*f ω) P := by
  obtain ⟨_,_,hb⟩ := h.bound
  exact bounded_mul hi ((h.read _ hr).mono (ℱ.le _) le_rfl) (hb.mono fun _ hw => hw r hr)

omit [IsProbabilityMeasure P] in
lemma const (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ) {f : Ω → ℝ}
    (hm : Measurable[ℱ s] f) (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    Multiplier P ℱ s t (fun w => f w.1) 0 := by
  refine ⟨(hm.mono (ℱ.le _) le_rfl).comp measurable_fst,
    fun _ hr => hm.mono (ℱ.mono hr.1) le_rfl,fun _ _ => measurable_const,
    ⟨max 0 C,le_max_left _ _,hb.mono fun _ hw _ _ => hw.trans (le_max_right _ _)⟩,
    ⟨0,measurable_const,ae_of_all _ fun _ => ?_⟩,ae_of_all _ fun ω => Scalar.const (f ω) s t⟩
  simp

omit [IsProbabilityMeasure P] in
lemma mul (h : Multiplier P ℱ s t B B') (k : Multiplier P ℱ s t A A') (hst : s ≤ t) :
    Multiplier P ℱ s t (fun w => B w*A w) (fun w => B' w*A w+B w*A' w) := by
  obtain ⟨C,hc,hC⟩ := h.bound
  obtain ⟨D,hd,hD⟩ := k.bound
  obtain ⟨F,hF⟩ := h.variation
  obtain ⟨G,hG⟩ := k.variation
  refine ⟨h.meas.mul k.meas,fun r hr => (h.read r hr).mul (k.read r hr),fun r hr =>
    ((h.rate r hr).mul (k.read r hr)).add ((h.read r hr).mul (k.rate r hr)),⟨C*D,by positivity,?_⟩,
    ⟨F*D+C*G,(hF.meas.mul k.meas).add (h.meas.mul hG.meas),?_⟩,?_⟩
  · filter_upwards [hC,hD] with ω hu hv r hr
    exact Jet.abs_product (hu r hr) (hv r hr)
  · filter_upwards [hC,hD,hF.path,hG.path,h.evolve,k.evolve] with ω hu hv hi hj he hf
    have hh := (he.mul hf).int hst
    have h₁ := hi.1.abs.mul_const D
    have h₂ := hj.1.abs.const_mul C
    refine ⟨hh,(integral_mono_ae hh.abs (h₁.add h₂) ?_).trans ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Jet.abs_sum (Jet.abs_product le_rfl (hv r (Ioc_subset_Icc_self hr)))
        (Jet.abs_product (hu r (Ioc_subset_Icc_self hr)) le_rfl)
    · rw [integral_add' h₁ h₂,integral_mul_const,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hi.2 hd) (mul_le_mul_of_nonneg_left hj.2 hc)
  · filter_upwards [h.evolve,k.evolve] with ω he hf
    exact he.mul hf

end Multiplier

namespace Driver

lemma product (h : Driver P ℱ s t U V W) (k : Multiplier P ℱ s t B B') :
    Balance P s t (payout B U) (earning B B' V W) := by
  obtain ⟨_,hv⟩ := k.variation
  obtain ⟨hi,hj⟩ := h.integrable hv
  have hm := k.mul_int h.int
  have hs : s ∈ Icc s t := ⟨le_rfl,h.le⟩
  have ht : t ∈ Icc s t := ⟨h.le,le_rfl⟩
  have ha := k.pay_int hs (h.corrected_int hs)
  have hb := k.pay_int ht (h.endpoint ht)
  have he := h.pay hs (k.read _ hs) ha
  refine ⟨hj.add hm,?_⟩
  change (∫ w, ((B'*V)+(B*W)) w ∂clock P s t) =
    (∫ ω, B (ω,t)*U t ω ∂P) - ∫ ω, B (ω,s)*U s ω ∂P
  rw [integral_add' hj hm,← h.inner k.rate hi hj,← integral_add' hi hm,← he,
    ← integral_sub hb ha,clock,integral_prod _ (hi.add hm)]
  apply integral_congr_ae
  filter_upwards [h.int.prod_right_ae,k.evolve] with ω hw hk
  exact hk.product h.le hw (U t ω)

end Driver
end StableHeat.Growth
