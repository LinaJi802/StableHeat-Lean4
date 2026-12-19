import checks.CountSquare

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

/-- A finite constant independent of j and of the cutoff d. -/
def secondRate (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  (highRate H + crossRate a B K H D) * (major a (relax D)*(K+1))

lemma secondRate_pos (a B) (hk : 0 < K) (H D) : 0 < secondRate a B K H D :=
  mul_pos (add_pos_of_pos_of_nonneg (highRate_pos H) (crossRate_nn _ _ hk.le ..))
    (mul_pos (major_pos ..) (add_pos hk one_pos))

variable (hs : Setup a d μ B K H U)
include hs

/-- The full second moment estimate (4.24). The variable S counts (4.21) for
both quantile replacements at the actual accepted marks. All coins are
known at time zero. -/
theorem second_moment :
    let S := countS U a d μ B K H
    let P := Randomized.sample a
    let L := ENNReal.ofReal (crossRate a B K H U.H)
    (∫⁻ z, S z ^ 2 ∂P) ≤ (∫⁻ z, S z ∂P) + L * (∫⁻ z, terminalSum U a d μ B K z ∂P) ∧
    (∫⁻ z, S z ∂P) + L * (∫⁻ z, terminalSum U a d μ B K z ∂P) =
      (∫⁻ z, S z ∂P) + L * (∫⁻ z, totalMass U a d μ B K z ∂P) ∧
    (∫⁻ z, S z ∂P) + L * (∫⁻ z, totalMass U a d μ B K z ∂P) ≤
      ENNReal.ofReal (secondRate a B K H U.H) := by
  have hm := mcountS a d μ B K H hs.hj
  have ht := mterminalSum U a d μ B K
  have hn : Measurable (fun c : Coins => ∫⁻ ω, countS U a d μ B K H (ω,c) ∂base a) :=
    hm.lintegral_prod_left'
  dsimp only
  refine ⟨?_,by rw [terminal_mean hs],?_⟩
  · rw [Randomized.sample,lintegral_prod_symm _ (hm.pow_const 2).aemeasurable,
      lintegral_prod_symm _ hm.aemeasurable,lintegral_prod_symm _ ht.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hn]
    refine lintegral_mono_ae ?_
    filter_upwards [Randomized.in_range] with c hc
    exact given_coins hs hc
  have h₁ := (first_mean hs).2
  have h₂ := (total_bounds hs le_rfl).2
  have hu := (highRate_pos H).le
  have hv := crossRate_nn a B hs.hK.le H U.H
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [← add_mul,secondRate,ENNReal.ofReal_mul (add_nonneg hu hv),ENNReal.ofReal_add hu hv]
  exact mul_le_mul_right h₂ _

theorem uniform_moments (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    let S := countS U a d μ B K H
    let P := Randomized.sample a
    ENNReal.ofReal (lowRate H*C) ≤ (∫⁻ z, S z ∂P) ∧
    (∫⁻ z, S z ∂P) ≤ ENNReal.ofReal (highRate H * (major a (relax U.H)*(K+1))) ∧
    (∫⁻ z, S z ^ 2 ∂P) ≤ ENNReal.ofReal (secondRate a B K H U.H) := by
  obtain ⟨h₁,h₂⟩ := first_mean hs
  obtain ⟨l,r⟩ := total_bounds hs he
  obtain ⟨h,h',h''⟩ := second_moment hs
  dsimp only
  rw [ENNReal.ofReal_mul (lowRate_pos H).le,ENNReal.ofReal_mul (highRate_pos H).le]
  exact ⟨(mul_le_mul_right l _).trans h₁,h₂.trans (mul_le_mul_right r _),
    h.trans (h'.trans_le h'')⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.second_moment
#print axioms StableHeat.Cut.Concentration.uniform_moments

