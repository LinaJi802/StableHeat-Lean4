import checks.AllRankPayments

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

variable (hs : Setup a d μ B K H U)
include hs

theorem success_probability (i) :
    (sample a).real (successAt U a d μ B K H i) ∈
      Icc (lowRate H * ∫ o, initialClaim U a d μ B K i o ∂sample a)
        (highRate H * ∫ o, initialClaim U a d μ B K i o ∂sample a) := by
  let J := liftValue a (unitEvent (successAt U a d μ B K H i))
  have hi := lift_integrable (initialClaim_int hs i)
  have hh : Integrable ((law a)[J | throughArrival a U.j i]) (law a) := integrable_condExp
  have he := (all_arrivals hs).mono fun _ h => (h i).1
  have h₁ := integral_mono_ae (hi.const_mul (lowRate H)) hh (he.mono fun _ h => h.1)
  have h₂ := integral_mono_ae hh (hi.const_mul (highRate H)) (he.mono fun _ h => h.2)
  have hm := successAt_meas a d μ B K H i hs.hj
  unfold J at h₁ h₂
  rw [integral_condExp (through_le a U.j i),integral_const_mul,lift_full a (unit_meas hm),
    unit_mean a hm,lift_full a (initialClaim_meas ..)] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem success_charge (i) :
    let m := ∫⁻ o, ENNReal.ofReal (initialClaim U a d μ B K i o) ∂sample a
    sample a (successAt U a d μ B K H i) ∈
      Icc (ENNReal.ofReal (lowRate H)*m) (ENNReal.ofReal (highRate H)*m) := by
  obtain ⟨hl,hu⟩ := success_probability hs i
  have he := ENNReal.ofReal_le_ofReal hl
  have hf := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_mul (lowRate_pos H).le] at he
  rw [ENNReal.ofReal_mul (highRate_pos H).le] at hf
  rw [ofReal_measureReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal (initialClaim_int hs i) (initialClaim_nn hs i)] at he hf
  exact ⟨he,hf⟩

theorem mean_by_rank :
    (∫⁻ o, countS U a d μ B K H o ∂sample a) =
      ∑' i, sample a (successAt U a d μ B K H i) := by
  have hm := fun i => (mflag (mrankHit a d μ B K H i hs.hj)).aemeasurable (μ := sample a)
  refine Eq.trans ?_ ((lintegral_tsum hm).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [good_list hs.ha U.j] with o ho
    exact rank_sum ho.choose_spec d μ B K H o.2
  exact tsum_congr fun i => flag_integral _ (mrankHit a d μ B K H i hs.hj)

theorem first_by_rank :
    let m := ∫⁻ o, totalMass U a d μ B K o ∂sample a
    (∫⁻ o, countS U a d μ B K H o ∂sample a) ∈
      Icc (ENNReal.ofReal (lowRate H)*m) (ENNReal.ofReal (highRate H)*m) := by
  dsimp only
  rw [mean_by_rank hs,initial_by_rank hs.ha,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum (fun i => (success_charge hs i).1),
    tsum_le_tsum (fun i => (success_charge hs i).2)⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.success_probability
#print axioms StableHeat.Cut.Ranked.success_charge
#print axioms StableHeat.Cut.Ranked.mean_by_rank
#print axioms StableHeat.Cut.Ranked.first_by_rank

