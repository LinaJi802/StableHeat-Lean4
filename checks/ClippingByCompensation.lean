import checks.ForecastWithMartingale

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma clip_decomposition (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hf : Mask f L) (hs : 0 ≤ s) (ht : s ≤ t) (K) :
    clip a d u f K t ≤ᵐ[base a] tested a d u.1 u.2 f s + (1/2*L) • netIntegral a d u s t +
      (testedNoise a d u f t - testedNoise a d u f s) := by
  filter_upwards [hu.evolves ha hd,good ha hd u.1,good ha hd u.2] with w ho hi hj
  have he := drift_by_net (zero_lt_one.trans ha.1) hd.le hi hj hf ho hs ht
  have hh := tested_increment (zero_lt_one.trans ha.1) hd.le hi hj hf hs ht
  rw [← drift_increment (zero_lt_one.trans ha.1) hd.le hi hj hf hs ht] at hh
  change cap K (track a d u f w t) ≤
    track a d u f w s + 1/2*L*netIntegral a d u s t w +
    (testedNoise a d u f t w - testedNoise a d u f s w)
  refine (cap_mono (hf.mass (ho t)).1 K).trans ?_
  change track a d u f w t ≤ _
  linarith only [he,hh]

theorem clip_by_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (hf : Mask f L) (hs : 0 ≤ s) (ht : s ≤ t) (hk : 0 ≤ K) :
    ∀ᵐ w ∂base a, inside f K (evolve a d u s w) →
      (base a)[clip a d u f K t | flow a s] w ≤ (1+L*(t-s))*clip a d u f K s w := by
  have he := forecast_with_noise (N := testedNoise a d u f) (tested_martingale ha hd u hf)
    hs ht (read_tested a d u.1 u.2 hf.reg.bb s)
    (int_tested ha hd u.1 u.2 hf.reg.bb hs) (net_integral_int ha hd hu hs t)
    (clip_int a d u hf.reg.bb hk t) (clip_decomposition ha hd hu hf hs ht K)
  filter_upwards [he,net_integral_cond ha hd hu hs ht,hu.evolves ha hd] with w hw hn ho hi
  refine hw.trans ?_
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hn,clip_exact hf (ho s) hi]
  have hb := mul_le_mul_of_nonneg_left hi.2 (mul_nonneg hf.pos (sub_nonneg.mpr ht))
  change localTest f (evolve a d u s w) + _ ≤ _ * localTest f (evolve a d u s w)
  linarith only [hb]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.clip_decomposition
#print axioms StableHeat.Cut.Concentration.clip_by_drift

