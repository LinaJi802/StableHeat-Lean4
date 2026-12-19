import checks.CoarseRestriction

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

variable {Z : World → ℝ}

lemma compare_large (hi : Integrable Z (base a)) (hr : r ≤ grid n) :
    eLpNorm (conditionalLarge a Z r - Z) 1 (base a) ≤
      eLpNorm (coarse a Z n - Z) 1 (base a) + eLpNorm (coarse a Z n - Z) 1 (base a) := by
  have hm : StronglyMeasurable[largeInformation r] (coarse a Z n) :=
    (show StronglyMeasurable[layers n] (coarse a Z n) from stronglyMeasurable_condExp).mono
      (large_mono hr)
  have hc : Integrable (coarse a Z n) (base a) := integrable_condExp
  have hd := condExp_sub hi hc (largeInformation r)
  rw [condExp_of_stronglyMeasurable (large_le r) hm hc] at hd
  have hu := eLpNorm_condExp_le_eLpNorm (m := largeInformation r)
    (μ := base a) (Z - coarse a Z n) (p := 1) le_rfl
  rw [eLpNorm_congr_ae hd,eLpNorm_sub_comm Z] at hu
  have he := eLpNorm_add_le (f := conditionalLarge a Z r - coarse a Z n)
    (g := coarse a Z n - Z) (μ := base a) (p := 1) le_rfl
  rw [sub_add_sub_cancel] at he
  exact he.trans (add_le_add_left hu _)

/-- No restriction on the sequence or rate at which the mark threshold vanishes. -/
theorem large_L1 (hm : Measurable Z) (hi : Integrable Z (base a)) :
    Tendsto (fun r => eLpNorm (conditionalLarge a Z r - Z) 1 (base a))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have he := (coarse_L1 hm hi).add (coarse_L1 hm hi)
  rw [zero_add] at he
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp he ε hε).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (grid_pos n))] with r hr
  exact (compare_large hi (le_of_lt hr)).trans hn

lemma large_approx (hm : Measurable Z) (hi : Integrable Z (base a))
    (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (base a).real {w | x ≤ |conditionalLarge a Z r w - Z w|} < y := by
  have he : TendstoInMeasure (base a) (conditionalLarge a Z) (𝓝[>] (0:ℝ)) Z :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (large_L1 hm hi)
  simpa only [Real.dist_eq] using
    (tendstoInMeasure_iff_measureReal_dist.mp he x hx).eventually (gt_mem_nhds hy)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.compare_large
#print axioms StableHeat.Cut.Concentration.large_L1
#print axioms StableHeat.Cut.Concentration.large_approx

