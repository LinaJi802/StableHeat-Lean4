import checks.ArrivalBounds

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

lemma mpoint (a d μ B K H c) (hj : 1 ≤ U.j) :
    Measurable (uncurry (point U a d μ B K H c)) :=
  mflag (mhit _ _ _ _ _ _ hj measurable_fst measurable_const measurable_snd)
lemma maccount (U a d μ B K c) : Measurable (uncurry (account U a d μ B K c)) :=
  (mflag (maccepted _ _ _ _ _ _ measurable_fst measurable_const measurable_snd)).mul
    (U.mmassAt _ _ _ measurable_fst measurable_snd).ennreal_ofReal
lemma mpay (U a d μ B K c) : Measurable (uncurry (pay U a d μ B K c)) :=
  (mflag (maccepted _ _ _ _ _ _ measurable_fst measurable_const measurable_snd)).mul
    (mearned _ _ _ _ measurable_fst measurable_snd).ennreal_ofReal

variable (hs : Setup a d μ B K H U)
include hs

lemma pay_counts (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    counts a (pay U a d μ B K c) = counts a (account U a d μ B K c) := by
  rw [arrival_eq (mpay ..),arrival_eq (maccount ..)]
  exact lintegral_congr fun _ => on_paid hs hc MeasurableSet.univ

lemma hit_counts (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1) :
    counts a (point U a d μ B K H c) ∈
      Icc (ENNReal.ofReal (lowRate H) * counts a (account U a d μ B K c))
        (ENNReal.ofReal (highRate H) * counts a (account U a d μ B K c)) := by
  rw [arrival_eq (mpoint _ _ _ _ _ _ _ hs.hj),arrival_eq (maccount ..),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (highRate H)) _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono fun _ => (on_success hs hc MeasurableSet.univ).1,
    lintegral_mono fun _ => (on_success hs hc MeasurableSet.univ).2⟩

/-- E ∑ Mᵢ(ℓᵢ) = E ∑ mᵢ for the original, unthinned selection. -/
theorem terminal_mean :
    (∫⁻ z, terminalSum U a d μ B K z ∂sample a) = ∫⁻ z, totalMass U a d μ B K z ∂sample a := by
  rw [Randomized.sample,lintegral_prod_symm _ (mterminalSum ..).aemeasurable,
    lintegral_prod_symm _ (mtotalMass ..).aemeasurable]
  exact lintegral_congr_ae (in_range.mono fun _ hc => pay_counts hs hc)

theorem first_mean :
    let m₀ := ∫⁻ z, totalMass U a d μ B K z ∂sample a
    (∫⁻ z, countS U a d μ B K H z ∂sample a) ∈
      Icc (ENNReal.ofReal (lowRate H)*m₀) (ENNReal.ofReal (highRate H)*m₀) := by
  dsimp only
  rw [Randomized.sample,lintegral_prod_symm _ (mcountS _ _ _ _ _ _ hs.hj).aemeasurable,
    lintegral_prod_symm _ (mtotalMass ..).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (highRate H)) _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono_ae (in_range.mono fun _ hc => (hit_counts hs hc).1),
    lintegral_mono_ae (in_range.mono fun _ hc => (hit_counts hs hc).2)⟩

lemma total_bounds (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    (∫⁻ z, totalMass U a d μ B K z ∂sample a) ∈
      Icc (ENNReal.ofReal C) (ENNReal.ofReal (major a (relax U.H)*(K+1))) := by
  constructor
  · have hm := mtotalMass U a d μ B K
    unfold value at he
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm (hs.toConditions.finite μ))] at he
    exact (ENNReal.ofReal_le_iff_le_toReal (hs.toConditions.finite μ)).mpr he
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (major a (relax U.H)*(K+1))) ?_).trans_eq
    (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates hs.ha U.j),
    Measure.quasiMeasurePreserving_snd.ae in_range] with v hw hu
  obtain ⟨S,hc⟩ := hw
  exact hs.toConditions.path_bound hc hu μ

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.pay_counts
#print axioms StableHeat.Cut.Concentration.hit_counts
#print axioms StableHeat.Cut.Concentration.terminal_mean
#print axioms StableHeat.Cut.Concentration.first_mean
#print axioms StableHeat.Cut.Concentration.total_bounds

