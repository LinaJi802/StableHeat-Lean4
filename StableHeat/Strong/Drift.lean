import StableHeat.Strong.Pair

/-! The ordinary time integral in the weak equation passes to the coupling. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}
  {u v : Density Ω} {P : Measure Ω}

def Distribution (P : Measure Ω) (X : Path Ω) (u : Density Ω) :=
  ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    (X w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y)

lemma observed_slices (hp : Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hr : Distribution P X u) (T) :
    ∀ᵐ w ∂P, ∀ᵐ r ∂spanTime T, Represents (X r w) (u r w) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with w hw
  filter_upwards [ae_mono (Measure.restrict_mono_set volume
    (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ h => h.1)) hw] with r hh
  exact ⟨hp.space _ _,hn _ _,hh⟩

lemma drift_eq (hp : Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hr : Distribution P X u) (hi : ∀ᵐ w ∂P, Integrable (panel u w) (strip t))
    (hf : Smooth f) (hs : 0 ≤ s) :
    ∀ᵐ w ∂P, drift X f w s t = smoothDrift s t f u w := by
  obtain ⟨C,hC⟩ := probe_bnd s t hf
  filter_upwards [observed_slices hp hn hr t,hi] with w hw he
  unfold drift smoothDrift
  rw [integral_prod _ (test_int he (probe_meas s t hf) hC),
    ← Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hs : Ioc s t ⊆ Ioc 0 t),
    ← integral_indicator measurableSet_Ioc]
  congr 1
  refine integral_congr_ae (hw.mono fun r hh => ?_)
  by_cases hy : r ∈ Ioc s t
  · rw [indicator_of_mem hy,hh.eval]
    simp only [pair,panel,probeDrift,ite_eq_left hy]
  · simp [hy,probeDrift]

def output {Ω : Type*} (X : Path Ω) (f : ℝ → ℝ) (s t : ℝ) (ω : Ω) :=
  eval (X t ω) f - eval (X s ω) f - drift X f ω s t

def single (a d : ℝ) (μ : State) (s t : ℝ) (f : ℝ → ℝ) :=
  Cut.reward a d μ s t (fun _ => f)

lemma single_aware {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) : Aware a (single a d μ s t f) := by
  obtain ⟨B,hB⟩ := hf.bound
  exact Cut.reward_aware ha hd μ hs hst (hf.meas.comp measurable_snd) fun _ => hB

end StableHeat.Joint

