import checks.SimultaneousWages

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

lemma restricted_marks {W : Mark → ℝ} (hm : Measurable W) (hn : ∀ p, 0 ≤ W p)
    (hs : 0 ≤ s) (hz : ∀ p : Mark, p.1 ∉ Ioc s t → W p = 0)
    (hi : Budget (volume.restrict (Ioc s t)) g B)
    (he : ∀ᵐ v ∂volume.restrict (Ioc s t),
      Budget (volume.prod (nu a)) (fun e => W (v,e)) (g v)) :
    Budget (intensity a) W B := by
  refine Budget.of_cap hm (ae_of_all _ hn) hi.pos (le_trans ?_ hi.cap)
  rw [intensity,lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
    ← Measure.restrict_restrict_of_subset (show Ioc s t ⊆ Ioi 0 from
      fun _ hr => hs.trans_lt hr.1),← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp he)] with v hv
  by_cases hm : v ∈ Ioc s t
  · rw [indicator_of_mem hm]
    exact (hv hm).cap
  have hw (e) : W (v,e) = 0 := hz _ hm
  simp only [hw,ENNReal.ofReal_zero,lintegral_zero,zero_le]

lemma slice_difference (hu : Represents μ f) (hv : Represents ν g) (hh : ∀ x, g x ≤ f x) :
    Budget volume (fun x => |f x-g x|) (mass μ-mass ν) := by
  refine ⟨ae_of_all _ fun _ => abs_nonneg _,(hu.slice.int.sub hv.slice.int).abs,?_⟩
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (hh _))]
  rw [integral_sub hu.slice.int hv.slice.int,← hu.total,← hv.total]
  exact le_rfl

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.restricted_marks
#print axioms StableHeat.Cut.ShortDip.slice_difference

