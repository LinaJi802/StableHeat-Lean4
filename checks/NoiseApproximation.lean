import checks.LargeMarks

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

/-- Hκ for κ = 2^(-n). -/
def coarse (a : ℝ) (F : World → ℝ) (n : ℕ) := (base a)[F | layers n]

lemma coarse_meas (a F n) : Measurable (coarse a F n) :=
  (stronglyMeasurable_condExp.mono (layers.le n)).measurable

lemma coarse_known (a F n) : known (grid n) (coarse a F n) :=
  factors stronglyMeasurable_condExp

/-- The filtration of large marks generates the Poisson σ-algebra modulo
null sets. Its conditional expectations converge in L¹. -/
theorem coarse_L1 {F : World → ℝ} (hf : Measurable F) (hi : Integrable F (base a)) :
    Tendsto (fun n => eLpNorm (coarse a F n - F) 1 (base a)) atTop (𝓝 0) := by
  obtain ⟨hm,he⟩ := reconstructed a hf
  have ht := (hi.congr he.symm).tendsto_eLpNorm_condExp (ℱ := layers) hm
  apply ht.congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae
    ((condExp_congr_ae (m := layers n) he).sub he)

lemma coarse_approx {F : World → ℝ} (hf : Measurable F) (hi : Integrable F (base a))
    (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ n in atTop, (base a).real {w | x ≤ |coarse a F n w - F w|} < y := by
  have he : TendstoInMeasure (base a) (coarse a F) atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (coarse_L1 hf hi)
  simpa only [Real.dist_eq] using
    (tendstoInMeasure_iff_measureReal_dist.mp he x hx).eventually (gt_mem_nhds hy)

lemma cutoff_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    Integrable (Area.cutoff a μ d) (base a) := by
  let Z := fun z : ℝ × World => mass (state a d μ z.1 z.2)
  have hm : Measurable Z := mass_meas.comp (mstate a d μ measurable_fst measurable_snd)
  have ht : ∀ᵐ t ∂Area.time, 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => zero_le_one.trans h.1.le
  have hi : Integrable Z (Area.time.prod (base a)) :=
    (Budget.uniform hm (fun _ => mass_nn _) (mass_nn μ)
      (ht.mono fun _ hs => mass_moment ha hd μ hs)).int
  have he : Area.cutoff a μ d = fun w => ∫ t, Z (t,w) ∂Area.time :=
    funext fun _ => integral_Icc_eq_integral_Ioc
  rw [he]
  exact hi.integral_prod_right

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.coarse_known
#print axioms StableHeat.Cut.Concentration.coarse_L1
#print axioms StableHeat.Cut.Concentration.coarse_approx
#print axioms StableHeat.Cut.Concentration.cutoff_int

