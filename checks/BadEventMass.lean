import checks.MoveEvent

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

lemma bad_square {D : Set World} {S : Outcome → ℝ≥0∞} (a) (hD : MeasurableSet D)
    (hm : Measurable S) :
    (∫⁻ z, flag (z.1 ∈ D) * S z ∂sample a)^2 ≤
      base a D * (∫⁻ z, S z ^ 2 ∂sample a) := by
  let Z := fun z : Outcome => flag (z.1 ∈ D)
  have hz : Measurable Z := mflag (measurable_fst hD)
  have hs : (∫⁻ z, (Z z)^2 ∂sample a) = base a D := by
    refine Eq.trans (lintegral_congr (g := Z) (fun z => ?_)) ?_
    · by_cases he : z.1 ∈ D <;> simp [Z,flag,he]
    rw [flag_integral _ (I := fun z : Outcome => z.1 ∈ D) (measurable_fst hD)]
    rw [show {z : Outcome | z.1 ∈ D} = D ×ˢ (univ : Set Coins) by ext; simp,
      Randomized.sample,Measure.prod_prod,measure_univ,mul_one]
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq (sample a) Real.HolderConjugate.two_two
    hz.aemeasurable hm.aemeasurable
  have hsq (x : ℝ≥0∞) : (x ^ (1/2:ℝ))^2 = x := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  simp only [ENNReal.rpow_two,hs] at he
  refine (pow_le_pow_left he 2).trans_eq ?_
  rw [mul_pow,hsq,hsq]

lemma positive_event {D : Set World} {S : Outcome → ℝ≥0∞}
    (hD : MeasurableSet D) (hm : Measurable S)
    (h₁ : 0 < x) (h₂ : 0 < y)
    (hl : ENNReal.ofReal x ≤ ∫⁻ z, S z ∂sample a)
    (hu : (∫⁻ z, S z ^ 2 ∂sample a) ≤ ENNReal.ofReal y)
    (he : (∫⁻ z, S z ∂sample a) ≤ 2 * ∫⁻ z, flag (z.1 ∈ D) * S z ∂sample a) :
    x^2 / (4*y) ≤ (base a).real D := by
  have h : ENNReal.ofReal x ^ 2 ≤ 2^2 * (base a D * ENNReal.ofReal y) := by
    refine (pow_le_pow_left (hl.trans he) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right ((bad_square a hD hm).trans (mul_le_mul_right hu _)) _
  have hi := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal h₁.le,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₂.le] at hi
  rw [div_le_iff₀ (by positivity),Measure.real_def]
  linarith only [hi]

/-- Every observable of the restricted noise stays separated with uniformly
positive probability once the candidate band is small enough. -/
theorem far_from_known {F : World → ℝ} (hs : Setup a d μ B K H U)
    (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r) (hf : known r F) (hm : Measurable F)
    (hc : 0 < C) (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    (lowRate H*C)^2/(4*secondRate a B K H U.H) ≤ (base a).real (deviation a μ d H F) := by
  obtain ⟨hl,_,hu⟩ := uniform_moments hs he
  have hD := mdeviation a μ d H hm
  exact positive_event hD (mcountS _ _ _ _ _ _ hs.hj) (mul_pos (lowRate_pos H) hc)
    (secondRate_pos _ _ hs.hK ..) hl hu (split_rankwise hs.ha hs.hj hD
      (rank_moves hs.ha hs.hd.1 hj hr hf μ B K H))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.bad_square
#print axioms StableHeat.Cut.Concentration.positive_event
#print axioms StableHeat.Cut.Concentration.far_from_known

