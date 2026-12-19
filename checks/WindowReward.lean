import checks.ProductLoss

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The integrand in (4.17) and the centered increment tested on Aᵤ.
No value of the process beyond the end of the stopped interval is used. -/
open Classical
variable {Y L' j H : ℝ → ℝ} {u : ℝ}

def yieldAt (a b L R T u : ℝ) (Y L' j : ℝ → ℝ) (E : ℝ) :=
  if gate L T R Y L' u ∧ u < T then chi (price a b) (u-L) j u * E else 0

def testIncrement (a C b L R T u : ℝ) (Y L' j H g : ℝ → ℝ) (t : ℝ) :=
  if gate L T R Y L' u then
    fluctuation (u-L) (min u t) (reward a C b u (u-L) j H)
      (productDrift a C b u (u-L) j H g)
  else 0

def entryValue (a C b L D R : ℝ) := survival a C b L * exp (-(D*R))

def waste (a C b l L D R T : ℝ) (Y L' j : ℝ → ℝ) (u : ℝ) :=
  2 * earlyFlag l T + entryValue a C b L D R * (prior l L T Y L' u / R) +
    loss a C b l L T j u

lemma entry_range (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b) (hl : 0 ≤ L)
    (hd : 0 ≤ D) (hr : 0 < R) :
    entryValue a C b L D R ∈ Ioc 0 1 := by
  have hs := surv_range ha hc (zero_lt_one.trans hb) hl
  exact ⟨mul_pos hs.1 (exp_pos _),(mul_le_of_le_one_right hs.1.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd hr.le)))).trans hs.2⟩

lemma waste_bound (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b) (hl : 0 ≤ L)
    (hd : 0 ≤ D) (hr : 0 < R) (l T u : ℝ) (Y L' j) :
    earlyFlag l T + loss a C b l L T j u ≤ waste a C b l L D R T Y L' j u := by
  have he := mul_nonneg (entry_range ha hc hb hl hd hr).1.le
    (div_nonneg (prior_nn l L T Y L' u) hr.le)
  unfold waste
  linarith only [he,(flag_range l T).1]

lemma yield_range (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hl : 0 ≤ L) (hu : l/2 + L ≤ u) {E : ℝ}
    (h : gate L T R Y L' u → RelativeBounds a C b l L T u j H g)
    (he : u < T → E = H u) :
    yieldAt a b L R T u Y L' j E ∈ Icc 0 1 := by
  unfold yieldAt
  split
  next hh =>
    have ht : u ∈ Icc (u-L) (min u T) := ⟨by linarith,le_min le_rfl hh.2.le⟩
    rw [he hh.2,← reward_end a C b]
    exact (h hh.1).stopped_reward ha hc hb hu ht
  exact ⟨le_rfl,zero_le_one⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.entry_range
#print axioms StableHeat.Growth.Sampling.waste_bound
#print axioms StableHeat.Growth.Sampling.yield_range

