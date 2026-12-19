import checks.LastJump

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

theorem segment_jumps (H : Segment N μ X u T) (hT : 0 ≤ T) (hf : SPDE.Test f) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioc (0:ℝ) T, SPDE.eval (X t w) f - SPDE.eval (Paper.prior X w t) f =
      ∫ p in Cloud.level t, Paper.atMark a u f w p ∂N.N w := by
  obtain ⟨τ,hτ,ht⟩ := H.equation
  let I := fun r => output X f 0 (min r T)
  have hj (n : ℕ) : ∀ᵐ w ∂P, ∀ t ∈ Ioo 0 (min (τ n w) (T+1)), ∀ d,
      Across (fun r => I r w) t d →
      d = ∫ p in Cloud.level t, integrand a u f (τ n) 0 T w p ∂N.N w := by
    have hi := (ht n f hf 0 le_rfl T hT le_rfl).extend (le_add_of_nonneg_right zero_le_one)
    have hk := stopped_known 0 T a H.predictable hf.meas (hτ.stopping n)
    refine hi.local_jump hk (by positivity) (fun w => min_le_right _ _) ?_
    intro r hr
    filter_upwards [capped_conditional H hτ ht n hf hr.1 hT] with w hw hs
    have h₀ : min r T ≤ τ n w := (min_le_left _ _).trans (le_min_iff.mp hs).1
    simpa only [I,innovation,min_eq_left (hτ.bounds n w).1,min_eq_left h₀,output] using hw
  filter_upwards [hτ.exhaust,ae_all_iff.mpr hj,H.cadlag] with w hw he hc t h
  obtain ⟨n,hn⟩ := (hw.eventually (eventually_gt_atTop t)).exists
  have hv : t < min (τ n w) (T+1) := lt_min hn (by linarith [h.2])
  rw [he n t ⟨h.1,hv⟩ _ (clipped_across hc hf h)]
  refine setIntegral_congr_fun (Cloud.mlevel _) (fun p hp => ?_)
  have hp' : p.1 = t := hp
  simp only [integrand,min_eq_left (hτ.bounds n w).1,Paper.atMark,hp',
    ite_eq_left (show t ∈ Ioc (0:ℝ) (min T (τ n w)) from ⟨h.1,le_min h.2 hn.le⟩)]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.segment_jumps

