import checks.StartingGuard

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Π at arbitrary clock times, including deterministic times where the
one-time measure is not assumed to have a density. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}

variable {K : ℝ}

def piValue (X Y : Path Ω) (a h : ℝ) (φ : ℝ → ℝ)
    (b : (ℝ × ℝ) × Ω) (τ : ℝ) :=
  let s := age h b.1.1 τ
  difference (X s b.2) (Y s b.2) (zoom a (b.1.1+h-s) b.1.2 (carrier a φ)) /
    testGap X Y a h b τ

def startPi (X Y : Path Ω) (a h C : ℝ) (b : (ℝ × ℝ) × Ω) :=
  piValue X Y a h (spatial a C) b (ell h/2)

lemma test_order (ha : a ∈ Ioo (1:ℝ) 2) (hC : Confining a C K)
    (hr : 0 < r) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (x) :
    difference μ η (infiniteTest a r x) ≤ difference μ η (zoom a r x (carrier a (spatial a C))) := by
  have hi := infinite_data ha hr x
  have hj := zoom_data (carrier_data ha hC.positive.le) hr a x
  rw [difference_integral ho hi.toBB,difference_integral ho hj.toBB]
  refine integral_mono hi.integrable hj.integrable (fun y => ?_)
  rw [zoom,carrier,← mul_assoc]
  exact le_mul_of_one_le_right (hi.nn y) (hC.one _)

lemma Live.pi_one (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hC : Confining a C K) (ht : t ∈ Icc 0 (spanTime h b₀.1.1)) :
    1 ≤ piValue X Y a h (spatial a C) b₀ t := by
  have hs := (hw.actual L.inRect.1 ht).1
  have hr : 0 < b₀.1.1+h-age h b₀.1.1 t := by linarith [hs.2,hw.step.1]
  have ho := L.onPath.1 _ (Icc_subset_Icc_right L.inRect.1.2 hs)
  obtain ⟨δ,hδ,hh⟩ := L.separated_test (Z := fun _ _ => 0) hw hz
  exact (one_le_div (hδ.trans_le (hh _ ht).1)).mpr (test_order hw.alpha hC hr ho _)

lemma start_cost (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) (hz : 0 < z)
    (ht : 1/2 ≤ T) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ))
    (hg : z * d ≤ difference μ η (cone a T x (T-T*exp (-t)))) :
    d * (difference μ η (zoom a (T-(T-T*exp (-t))) x (carrier a (spatial a C))) /
      difference μ η (cone a T x (T-T*exp (-t)))) ≤
      firstCap a C * exp (p a*t) * ((mass μ - mass η)/z) := by
  let r := T-(T-T*exp (-t))
  have hr : 0 < r := by unfold r; rw [sub_sub_cancel]; exact mul_pos (by linarith) (exp_pos _)
  have hV := zoom_data (carrier_data ha hc) hr a x
  have hp := Growth.nonneg ho hV
  have hD : 0 ≤ difference μ η (cone a T x (T-T*exp (-t))) := Growth.nonneg ho (infinite_data ha hr x)
  have hu := diff_bound ho hV.toBB (C := firstCap a C * exp (p a*t)) (fun y => by
    have hh := carrier_ceiling ha hc ht x t y
    rw [show T - T*(1-exp (-t)) = r by unfold r; ring] at hh
    exact hh)
  rw [← mul_div_assoc (firstCap a C * _),le_div_iff₀' hz,← mul_assoc]
  refine le_trans ?_ hu
  exact (mul_le_mul_of_nonneg_right hg (div_nonneg hp hD)).trans (by
    rcases hD.eq_or_lt with he|he
    · change 0 = difference μ η (cone a T x (T-T*exp (-t))) at he
      rw [← he,zero_mul]
      exact hp
    exact (mul_div_cancel₀ _ he.ne').le)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.test_order
#print axioms StableHeat.Growth.Sampling.Live.pi_one
#print axioms StableHeat.Growth.Sampling.start_cost

