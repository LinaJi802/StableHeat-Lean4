import checks.StationaryNoJumps

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open SPDE.Dynkin
variable {b d x : ℝ}

def slopePair (μ ν : State) (h x : ℝ) : Jet.Vec Bool :=
  fun i => if i then deriv (fun r => M r x ν) h else deriv (fun r => M r x μ) h

lemma drift_at_density (hf : Represents μ f)
    (hh : 0 < h) (x) :
    pair f (halfLap (heatTest h x)) = deriv (fun r => M r x μ) h := by
  rw [halfLap_pair,← hf.eval]
  exact Manuscript.Details.heat_test_drift hh x μ

omit [IsProbabilityMeasure P] in
lemma fixed_state_drift (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    let S := still P a s t (heatTest h x) X Y u v
    ∀ᵐ w ∂clock P s t,
      S.state w = probe X Y w.2 h x w.1 ∧
      S.drift w = slopePair (X w.2 w.1) (Y w.2 w.1) h x := by
  filter_upwards [hx.slices hs t,hy.slices hs t] with w hu hv
  constructor
  · funext i; simp only [still,Ito.sample,observed_focus,probe,heat,M,hu.eval,hv.eval]
  · funext i; simp only [still,Ito.sample,observed_focus,slopePair,drift_at_density hu hh x,drift_at_density hv hh x]

omit [IsProbabilityMeasure P] in
lemma fixed_no_drift (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (t x) :
    let S := still P a s t (heatTest h x) X Y u v
    ∀ᵐ w ∂clock P s t, total (S.state w) = 0 → S.drift w = 0 := by
  dsimp only
  filter_upwards [fixed_state_drift hx hy hs hh t x] with w hw
  rw [hw.1,hw.2]
  intro he
  have hz : M h x (X w.2 w.1) + M h x (Y w.2 w.1) = 0 := he
  obtain ⟨hx₀,hy₀⟩ := Manuscript.Details.zero_pair_states hh hz
  rw [hx₀,hy₀]
  ext i
  simp [slopePair,M,SPDE.eval]

end StableHeat.Physical

#print axioms StableHeat.Physical.drift_at_density
#print axioms StableHeat.Physical.fixed_state_drift
#print axioms StableHeat.Physical.fixed_no_drift

