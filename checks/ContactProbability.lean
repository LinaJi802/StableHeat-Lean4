import checks.ClockExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Quantitative exceptional probability, assuming just the terminal L²
identities for the two compensated integrals under the changed law. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {S : Ω → LogSample} {M V : Ω → ℝ}

structure IsometryAt (P : Measure Ω) (M V : Ω → ℝ) : Prop where
  mart : Integrable (fun w => M w ^ 2) P
  bracket : Integrable V P
  equals : (∫ w, (M w)^2 ∂P) = ∫ w, V w ∂P

lemma IsometryAt.bound (hM : IsometryAt P M V) (hV : ∀ᵐ w ∂P, V w ≤ C*l)
    (hl : 0 < l) (hd : 0 < d) :
    P.real {w | (d*l)^2 ≤ M w ^ 2} ≤ (C / d^2) / l := by
  have hb := integral_mono_ae hM.bracket (integrable_const (C*l)) hV
  rw [integral_const,probReal_univ,one_smul] at hb
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    hM.mart ((d*l)^2)
  rw [hM.equals] at ht
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (d*l)^2)).mp
  exact (ht.trans hb).trans_eq (by field_simp)

namespace LogSample

def leaves (S : Ω → LogSample) := {w | (S w).E < (S w).T}
def lowStart (l : ℝ) (S : Ω → LogSample) := {w | log ((S w).G (l/2)) < -l/10}
def premature (l : ℝ) (S : Ω → LogSample) := {w | (S w).stop l < (S w).T}

structure SecondMoments (P : Measure Ω) (S : Ω → LogSample) (l C : ℝ) : Prop where
  law : ∀ᵐ w ∂P, (S w).Good l C
  like : IsometryAt P (fun w => (S w).mr l) (fun w => (S w).vr l)
  gap : IsometryAt P (fun w => (S w).mg l) (fun w => (S w).vg l)

theorem premature_bound (hM : SecondMoments P S l C) (hl : 0 < l) :
    P.real (premature l S) ≤ P.real (leaves S) + P.real (lowStart l S) +
      (1024/9+2000*C)/l ∧
    ∀ᵐ w ∂P, (S w).total l ≤ 9*(S w).T := by
  let A := {w | ((3/32)*l)^2 ≤ (S w).mr l ^ 2}
  let B := {w | ((1/10)*l)^2 ≤ (S w).mg l ^ 2}
  have ha : P.real A ≤ (1/(3/32)^2)/l := hM.like.bound
    (hM.law.mono fun w hw => by simpa only [one_mul] using hw.estimates.2.2.2.1) hl (by norm_num)
  have hb : P.real B ≤ (20*C/(1/10)^2)/l := hM.gap.bound
    (hM.law.mono fun w hw => hw.estimates.2.2.2.2) hl (by norm_num)
  have hs : premature l S ≤ᵐ[P] (leaves S ∪ lowStart l S) ∪ (A ∪ B) := by
    filter_upwards [hM.law] with w hw he
    rcases hw.early he with h|h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (pow_le_pow_left₀ (by positivity)
        (by linarith only [h] : 3/32*l ≤ (S w).mr l) 2))
    · refine Or.inr (Or.inr ?_)
      change ((1/10)*l)^2 ≤ (S w).mg l ^ 2
      rw [← neg_sq ((S w).mg l)]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2
  have hu := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hs)
  refine ⟨le_trans hu ?_,hM.law.mono fun w hw => hw.estimates.1⟩
  refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) ?_)
  exact (measureReal_union_le A B).trans ((add_le_add ha hb).trans_eq (by ring))

end LogSample

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.IsometryAt.bound
#print axioms StableHeat.Growth.Sampling.LogSample.premature_bound

