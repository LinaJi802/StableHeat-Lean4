import checks.WindowEstimate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Form of the stopped stochastic identities used in the two integrations.
The hypothesis on each centered increment is an equality of expectations
at finite cutoffs. It contains no bound on the integral in (4.13). -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y L' j dY dL B : Ω → ℝ → ℝ} {T' : Ω → ℝ} {K : ℝ}

structure Compensated (P : Measure Ω) (s : ℝ) (T : Ω → ℝ) (B Y D : Ω → ℝ → ℝ) : Prop where
  drift : ∀ᵐ w ∂P, ∀ n, IntegrableOn (D w) (Ioc s (cutTime (T w) (B w) n))
  balance : ∀ n, Centered P (fun w =>
    fluctuation s (cutTime (T w) (B w) n) (Y w) (D w))

def totalTime (l : ℝ) (T : Ω → ℝ) (Y L j : Ω → ℝ → ℝ) (w : Ω) :=
  acc l (T w) (occupation (Y w) (L w) (j w))

lemma expected_allowance [IsProbabilityMeasure P] {I : Ω → ℝ}
    (hi : Budget P I x) (hc : 0 < c) (hl : 0 ≤ l) (hb : 0 ≤ b) (hK : 0 ≤ K) (hk : 0 ≤ k) :
    Budget P (fun w => allowance l c K k b (I w)) (allowance l c K k b x) := by
  have hu : Budget P (fun _ => 20*l + c⁻¹*(b+K*(2*l))) (20*l + c⁻¹*(b+K*(2*l))) := by
    simpa only [probReal_univ,one_mul] using
      Budget.constant P (show 0 ≤ 20*l + c⁻¹*(b+K*(2*l)) by positivity)
  have hv : Budget P (fun _ => k*(20*l)) (k*(20*l)) := by
    simpa only [probReal_univ,one_mul] using
      Budget.constant P (show 0 ≤ k*(20*l) by positivity)
  exact hu.add ((hi.add hv).scale (by norm_num : (0:ℝ) ≤ 4))

theorem localized_average [IsProbabilityMeasure P]
    (hc : 0 < c) (hl : 0 ≤ l) (hb : 0 ≤ b) (hK : 0 ≤ K) (hk : 0 ≤ k)
    (hi : Budget P (fun w => L' w (l/2)) x)
    (hy : Compensated P 0 T' B Y dY) (hg : Compensated P (l/2) T' B L' dL)
    (hu : ∀ᵐ w ∂P, Y w 0 ≤ b ∧
      WindowControl l (T' w) c K k (Y w) (L' w) (j w) (dY w) (dL w) ∧
      ∀ᶠ n : ℕ in atTop, cutTime (T' w) (B w) n = T' w)
    (hm : AEMeasurable (totalTime l T' Y L' j) P) :
    Budget P (totalTime l T' Y L' j) (allowance l c K k b x) := by
  let M := fun n w =>
    noisePart l c (cutTime (T' w) (B w) n) (Y w) (L' w) (dY w) (dL w)
  have hM (n) : Centered P (M n) :=
    ((hy.balance n).scale c⁻¹).add ((hg.balance n).scale 4)
  refine stopped_fatou (expected_allowance hi hc hl hb hK hk) hM hm ?_ ?_ ?_
  · filter_upwards [hu] with w hw
    exact integral_nonneg_of_ae ((hw.2.1.positive ⟨hw.2.1.horizon.1,le_rfl⟩).mono
      fun _ hv => zero_le_one.trans hv)
  · filter_upwards [hu,hy.drift,hg.drift] with w hw hy' hg' n
    have h := (hw.2.1.estimate (cut_range hw.2.1.horizon.1 n) hw.1 (hy' n) (hg' n)).2
    exact h.1.trans h.2
  filter_upwards [hu,hy.drift,hg.drift] with w hw hy' hg'
  filter_upwards [hw.2.2] with n hn
  have h := (hw.2.1.estimate (cut_range hw.2.1.horizon.1 n) hw.1 (hy' n) (hg' n)).2.2
  rw [hn] at h
  unfold M
  rw [hn]
  exact h

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.expected_allowance
#print axioms StableHeat.Growth.Sampling.localized_average

