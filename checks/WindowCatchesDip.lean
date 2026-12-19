import checks.DipStopping

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)

lemma window_upper {u : Timeline 1} (hu : ⇑u =ᵐ[Joint.spanTime 1] g)
    (hs : 0 ≤ s) (hr : 0 < r) (ht : s+r ≤ 1) (hl : ∀ t ∈ Ioc s (s+r), g t ≤ c) :
    avg r u s ≤ c := by
  have hi : Integrable g (volume.restrict (Ioc s (s+r))) :=
    ((L1.integrable_coeFn u).congr hu).mono_measure
      (Measure.restrict_mono_set _ (Ioc_subset_Ioc hs ht))
  have he : (∫ t in Ioc s (s+r), g t) ≤ ∫ _ in Ioc s (s+r), c := by
    apply integral_mono_ae hi (integrable_const c)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hl t ht
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : s ≤ s+r),smul_eq_mul] at he
  rw [avg,WindowLimit.window_eq hu hs ht,div_le_iff₀ hr]
  linarith

theorem missed_dip {u : Timeline 1} (hs : s ∈ Icc (0:ℝ) T) (hr : 0 < r) (ht : T+r ≤ 1)
    (hf : Continuous f) (hu : ⇑u =ᵐ[Joint.spanTime 1] g)
    (ho : u ∈ WindowLimit.good T r f) (he : g s ≤ f s)
    (hd : ∀ v ∈ Icc (0:ℝ) r, |g (s+v)-g s| ≤ z) :
    f s/2 ≤ z ∧ g (s+r) ≤ 3*z := by
  have hi : 3/2*f s < avg r u s :=
    (WindowLimit.good_iff (hs.1.trans hs.2) hr hf.continuousOn).mp ho s hs
  have hh : avg r u s ≤ g s+z := by
    apply window_upper hu hs.1 hr ((add_le_add_left hs.2 _).trans ht)
    intro t h
    have hh := (abs_le.mp (hd (t-s) ⟨sub_nonneg.mpr h.1.le,by linarith [h.2]⟩)).2
    rw [add_sub_cancel] at hh
    linarith
  have hk := (abs_le.mp (hd r ⟨hr.le,le_rfl⟩)).2
  constructor <;> linarith

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.window_upper
#print axioms StableHeat.Cut.ShortDip.missed_dip

