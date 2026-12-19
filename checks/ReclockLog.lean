import checks.ActiveIntensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma age_continuous (h t : ℝ) : Continuous (age h t) :=
  continuous_iff_continuousAt.mpr fun u => (age_deriv h t u).continuousAt

lemma age_left (hh : 0 < h) (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (age h t) (𝓝[<] u) (𝓝[<] (age h t u)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(age_continuous h t).continuousWithinAt,
    by filter_upwards [self_mem_nhdsWithin] with v hv; exact age_monotone hh ht hv⟩

lemma age_right (hh : 0 < h) (ht : 0 ≤ t) (hu : u < spanTime h t) :
    Tendsto (age h t) (𝓝[≥] u) (𝓝[Icc (age h t u) t] (age h t u)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(age_continuous h t).continuousWithinAt,?_⟩
  filter_upwards [Icc_mem_nhdsGE hu] with v hv
  have hm := (age_monotone hh ht).monotone
  exact ⟨hm hv.1,(hm hv.2).trans_eq (span_endpoints hh ht).2.2⟩

lemma reclock_likelihood {E : ℝ} (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1)
    (he : E ≤ spanTime h t) (hf : ∀ r ≤ age h t (ell h/2), f r = 0)
    (hr : ∀ r ∈ Icc (0:ℝ) t, Tendsto f (𝓝[Icc r t] r) (𝓝 (f r)))
    (hl : ∀ r ∈ Ioc (0:ℝ) t, Tendsto f (𝓝[<] r) (𝓝 (g r)))
    (hd : ∀ r ∈ Ioc (0:ℝ) t, f r ≤ g r) :
    LikelihoodPath (ell h) E (fun τ => f (age h t τ)) := by
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have hm := age_monotone hw.step.1 ht₀
  refine ⟨fun τ hτ => hf _ (hm.monotone hτ),fun τ hτ => ?_,fun τ hτ => ?_⟩
  · have hu := hτ.2.trans_le he
    have hv := (hw.actual ht (show τ ∈ Icc (0:ℝ) (spanTime h t) from
      ⟨by linarith [hτ.1,hw.lower],hu.le⟩)).1
    exact (hr _ hv).comp (age_right hw.step.1 ht₀ hu)
  · have hv : age h t τ ∈ Ioc (0:ℝ) t := by
      have hy : 0 < τ := by linarith [hw.lower,hτ.1]
      exact ⟨(span_endpoints hw.step.1 ht₀).2.1.symm.trans_lt (hm hy),
        (hm.monotone (hτ.2.trans he)).trans_eq (span_endpoints hw.step.1 ht₀).2.2⟩
    exact ⟨_,(hl _ hv).comp (age_left hw.step.1 ht₀ τ),hd _ hv⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.age_left
#print axioms StableHeat.Growth.Sampling.age_right
#print axioms StableHeat.Growth.Sampling.reclock_likelihood

