import checks.Damping

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The tangent to q log q at the actual weighted average.
Using this tangent avoids presupposing that f₀ log f₀ is bounded. -/
variable {A B : ℝ → ℝ}

lemma entropy_tangent (hx : 0 < x) (hy : 0 < y) :
    (1+log y)*x-y ≤ x*log x := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',sub_mul (y/x) 1,div_mul_cancel₀ _ hx.ne'] at h
  linarith only [h]

lemma weighted_one (S : Scene f g) (hv : Data V) (he : D = spread V f g) (hD : 0 < D)
    (hVA : Data (fun y => V y*A y)) (hl : ∀ y, 1 ≤ A y) :
    1 ≤ PiD D V f g A := by
  obtain ⟨hi,hu⟩ := excess_int S hv
  have hs : (∫ y, excess V f g y) ≤ ∫ y, excess V f g y*A y :=
    integral_mono_ae hi (weighted_integrable S hVA)
      ((excess_nn S hv).mono fun y hy => le_mul_of_one_le_right hy (hl y))
  rw [hu,← he] at hs
  exact (one_le_div hD).mpr hs

lemma weighted_linear (S : Scene f g) (hv : Data V) (he : D = spread V f g) (hD : 0 < D)
    (hVA : Data (fun y => V y*A y))
    (hi : Integrable (fun y => excess V f g y*B y))
    (h : ∀ y, B y ≤ c - d*A y) :
    PiD D V f g B ≤ c - d * PiD D V f g A := by
  obtain ⟨hj,hu⟩ := excess_int S hv
  have hk := weighted_integrable S hVA
  have hh : (∫ y, excess V f g y*B y) ≤
      ∫ y, c*excess V f g y - d*(excess V f g y*A y) := by
    refine integral_mono_ae hi ((hj.const_mul c).sub (hk.const_mul d))
      ((excess_nn S hv).mono fun y hy => ?_)
    exact (mul_le_mul_of_nonneg_left (h y) hy).trans_eq (by ring)
  rw [integral_sub (hj.const_mul _) (hk.const_mul _),integral_const_mul,
    integral_const_mul,hu,← he] at hh
  rw [PiD,PiD,div_le_iff₀ hD,sub_mul,mul_assoc,div_mul_cancel₀ _ hD.ne']
  exact hh

lemma weighted_entropy (S : Scene f g) (hv : Data V)
    (he : D = spread V f g) (hD : 0 < D)
    (hVA : Data (fun y => V y*A y))
    (hi : Integrable (fun y => excess V f g y*B y)) (hA : ∀ y, 1 ≤ A y)
    (hk : ∀ y, B y ≤ C - (1/4)*A y*log (A y)) :
    PiD D V f g B ≤ C - 1/4 * PiD D V f g A * log (PiD D V f g A) := by
  let u := PiD D V f g A
  have hu : 0 < u := zero_lt_one.trans_le (weighted_one S hv he hD hVA hA)
  have hm (y) : B y ≤ C+u/4 - ((1+log u)/4)*A y := by
    have hl := entropy_tangent (zero_lt_one.trans_le (hA y)) hu
    linarith only [hl,hk y]
  exact (weighted_linear S hv he hD hVA hi hm).trans_eq (by unfold u;ring)

lemma gen_integrable (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hc : 0 ≤ C) (x) :
    Integrable (fun y => excess (infiniteTest a r x) f g y *
      centered r x (genF a (spatial a C)) y) := by
  let φ := spatial a C
  have hm : BB (move a (carrier a φ)) := by
    rw [carrier_spatial ha]
    exact bell_move_bb _ _
  have hv := zoom_bb hm a r x
  have hj : Integrable (excess (zoom a r x (move a (carrier a φ))) f g) := by
    refine ((S.high.integral hv).sub (S.low.integral hv)).congr (ae_of_all _ fun y => ?_)
    exact (sub_mul _ _ _).symm
  have h₁ := prod_data (potential_data ha r x) (zoom_data (carrier_data ha hc) hr a x)
  have hi : Integrable (fun y => excess (infiniteTest a r x) f g y *
      (potential a r x y * centered r x φ y)) := by
    refine (excess_int S h₁).1.congr (ae_of_all _ fun y => ?_)
    dsimp only [excess,zoom,carrier,centered,infiniteTest,coord,φ]
    ring
  exact (hj.sub hi).congr (ae_of_all _ (site_heat ha (spatial_smooth ha C) r x f g))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.weighted_one
#print axioms StableHeat.Growth.Sampling.weighted_linear
#print axioms StableHeat.Growth.Sampling.weighted_entropy
#print axioms StableHeat.Growth.Sampling.gen_integrable

