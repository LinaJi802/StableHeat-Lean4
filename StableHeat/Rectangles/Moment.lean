import StableHeat.Rectangles.Lower

/-! First moments of small densities (introduction and end of §3.2). -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R τ : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma split_moment {U : Ω → ℝ} (hm : Measurable U) (hn : ∀ w, 0 ≤ U w)
    (hb : 0 < b) (hc : 0 < c) :
    c*b*P.real {w | U w ∈ Icc (c*b) b} ≤ (∫ w in {w | U w ∈ Icc (c*b) b}, U w ∂P) ∧
    (∫ w in {w | U w ∈ Icc (c*b) b}, U w ∂P) ≤ (∫ w in {w | 0 < U w ∧ U w ≤ b}, U w ∂P) ∧
    (∫ w in {w | 0 < U w ∧ U w ≤ b}, U w ∂P) ≤ b*P.real {w | 0 < U w ∧ U w ≤ b} := by
  let A := {w | U w ∈ Icc (c*b) b}
  let B := {w | 0 < U w ∧ U w ≤ b}
  have hA : MeasurableSet A := measurableSet_Icc.preimage hm
  have hB : MeasurableSet B := measurableSet_Ioc.preimage hm
  have he : A ⊆ B := fun _ hw => ⟨(mul_pos hc hb).trans_le hw.1,hw.2⟩
  have hi : IntegrableOn U B P := by
    apply Integrable.of_bound hm.aestronglyMeasurable b
    filter_upwards [ae_restrict_mem hB] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (hn w)]
    exact hw.2
  refine ⟨?_,setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ hw => he hw),?_⟩
  · rw [mul_comm (c*b),← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) (hi.mono_set he) hA (fun _ hw => hw.1)
  · rw [mul_comm b,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hi (integrable_const _) hB (fun _ hw => hw.2)

lemma moment_power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    h^γ a*(h^γ a)^q a (Lambda a) = h^Lambda a := by
  rw [← rpow_mul hh.le,← rpow_add hh]
  congr 1
  linear_combination (scaling_identities (l := Lambda a) ha).1

theorem small_moment (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ k > 0, ∃ K > 0, ∃ h₀ > 0,
      ∀ᵐ z ∂spacetime, z.1 ∈ Icc τ T → |z.2| ≤ D → ∀ h ∈ Ioc (0:ℝ) h₀,
      k*h^Lambda a ≤ (∫ w in {w | u z.1 w z.2 ∈ Icc (θ*h^γ a) (h^γ a)}, u z.1 w z.2 ∂P) ∧
      (∫ w in {w | u z.1 w z.2 ∈ Icc (θ*h^γ a) (h^γ a)}, u z.1 w z.2 ∂P) ≤
        (∫ w in {w | 0 < u z.1 w z.2 ∧ u z.1 w z.2 ≤ h^γ a}, u z.1 w z.2 ∂P) ∧
      (∫ w in {w | 0 < u z.1 w z.2 ∧ u z.1 w z.2 ≤ h^γ a}, u z.1 w z.2 ∂P) ≤ K*h^Lambda a := by
  obtain ⟨θ,hθ,k,hk,K,hK,b,hb,hs⟩ := small_values S ha hμ hτ hT D
  have hg := gamma_pos ha
  refine ⟨θ,hθ,θ*k,mul_pos hθ.1 hk,K,hK,b^(γ a)⁻¹,by positivity,?_⟩
  filter_upwards [hs] with z hz ht hx h hh
  have hp := rpow_pos_of_pos hh.1 (γ a)
  have he := (rpow_le_rpow hh.1.le hh.2 hg.le).trans_eq (rpow_inv_rpow hb.le hg.ne')
  obtain ⟨hu,hv⟩ := hz ht hx _ ⟨hp,he⟩
  obtain ⟨hl,hm,hr⟩ := split_moment (P := P) (S.predictable.sample z.1 z.2)
    (fun w => S.nonneg z.1 w z.2) hp hθ.1
  rw [← moment_power ha hh.1]
  refine ⟨le_trans ?_ hl,hm,hr.trans ?_⟩
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu (mul_pos hθ.1 hp).le)
  · exact (mul_le_mul_of_nonneg_left hv hp.le).trans_eq (by ring)

end StableHeat.Mix
