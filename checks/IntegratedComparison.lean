import checks.ShortScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

lemma upper_interval {f : ℝ → ℝ} (hH : H ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hε : 0 < ε)
    (hC : 0 < C) (hd : IntegrableOn d (Ioc 0 1)) (hn : ∀ h, 0 ≤ d h)
    (hi : IntegrableOn f (Ioc 0 H))
    (ht : ∀ᵐ h ∂volume.restrict (Ioc (b*H) H), f h ≤ ε+C*H*d h) :
    (∫ h in Ioc (b*H) H, f h)/H ≤ ε+C*(∫ h in Ioc 0 H, d h) := by
  have hp := mul_pos hb.1 hH.1
  have hu := Ioc_subset_Ioc hp.le (le_refl H)
  have hj := hd.mono_set (Ioc_subset_Ioc_right hH.2)
  have hk : IntegrableOn (fun h => ε+C*H*d h) (Ioc 0 H) :=
    (integrable_const _).add (hj.const_mul _)
  have hl := integral_mono_ae (hi.mono_set hu) (hk.mono_set hu) ht
  have hw := hl.trans (setIntegral_mono_set hk (ae_of_all _ fun x =>
    add_nonneg hε.le (mul_nonneg (mul_pos hC hH.1).le (hn x))) (Eventually.of_forall hu))
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const_mul,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hH.1.le,smul_eq_mul] at hw
  rw [div_le_iff₀ hH.1]
  exact hw.trans_eq (by ring)

theorem comparable_integrated (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (E : Ground a) :
    ∃ d : ℝ → ℝ, IntegrableOn d (Ioc 0 1) ∧ (∀ h, 0 ≤ d h) ∧
      (∀ᵐ h ∂volume.restrict (Ioc (0:ℝ) 1), Geometric.I θ P τ T E u v h = ENNReal.ofReal (h*d h)) ∧
      ∃ C > 0, (∀ H ∈ Ioc (0:ℝ) 1,
        (∫ h in Ioc (b*H) H, window θ T P τ a hL u v H h)/H ≤ ε+C*(∫ h in Ioc 0 H, d h)) ∧
        Tendsto (fun H => C*(∫ h in Ioc 0 H, d h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,hi,hd,hI⟩ := log_density_from_jumps θ T hx hy ha E hτ
  obtain ⟨C,hC,hc⟩ := comparable_cap θ T hx hy ha hτ hl hL hb he E hd hI
  obtain ⟨K,_,hK⟩ := short_time θ T hx hy ha hτ hL
  refine ⟨d,hi,hd,hI,C,hC,fun H hH => ?_,?_⟩
  · have hw := hK H hH.1 1 ⟨zero_lt_one,le_rfl⟩
    rw [one_mul] at hw
    exact upper_interval hH hb he hC hi hd hw.int (hc H hH)
  simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (primitive_zero hi)

end Details

end Manuscript

#print axioms Manuscript.Details.upper_interval
#print axioms Manuscript.Details.comparable_integrated

