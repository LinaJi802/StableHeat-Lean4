import checks.RelativeMass

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The sharp coefficient is 1/α. Here it is kept explicitly, also
on the boundary where the larger density vanishes. -/

lemma root_slope (ha : 1 < a) (hv : 0 ≤ v) (hx : v ≤ x) :
    1/a * ((x-v)/x) * x^(1/a) ≤ root a x - root a v := by
  have hp := zero_lt_one.trans ha
  rcases (hv.trans hx).eq_or_lt with hh|hh
  · have hv₀ : v = 0 := le_antisymm (hx.trans_eq hh.symm) hv
    rw [← hh,hv₀,sub_self,sub_self,zero_div,mul_zero,zero_mul]
  have he := slope_concave (r := 1/a) ⟨by positivity,(div_lt_one hp).mpr ha⟩ hv hx le_rfl
  rw [rpow_sub hh,rpow_one] at he
  exact le_trans (le_of_eq (by ring)) he

lemma exact_scale (ha : 1 < a) (hr : 0 < r) :
    (r^(-p a))^(1/a) = r^(1/a)*r^(-p a) := by
  rw [← rpow_mul hr.le,← rpow_add hr]
  congr 1
  have hp := zero_lt_one.trans ha
  have hh := sub_pos.mpr ha
  unfold p
  field_simp
  ring

lemma rooted (ha : 1 < a) (hr : 0 < r) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : v ≤ x) (hw : 0 ≤ w) :
    1/a * (w/D * ((x-v)/x)) * (r^(-p a)*x)^(1/a) ≤
      r^(1/a)*(offset a x v (r^(-p a)*w)/D) := by
  have hh := mul_le_mul_of_nonneg_left (root_slope ha hv hx)
    (show 0 ≤ r^(1/a)*r^(-p a)*(w/D) by positivity)
  rw [mul_rpow (rpow_nonneg hr.le _) (hv.trans hx),exact_scale ha hr,offset]
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

lemma charge_point (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D)
    (hg : 0 ≤ g y) (hfg : g y ≤ f y) (x : ℝ) :
    ((1/a) * massRatio a D r x f g (coord r x y))^a * scaledX a r f y ≤
      r * star a D (infiniteTest a r x) f g y := by
  have hp := zero_lt_one.trans ha.1
  have hv := (spectral.1 a ha).positive ((y-x)/√r)
  have hx := hg.trans hfg
  have hl := sub_nonneg.mpr hfg
  have ho : 0 ≤ dx a (infiniteTest a r x) f g y :=
    offset_nn hp hg hfg ((infinite_data ha hr x).nn y)
  unfold dx infiniteTest at ho
  unfold massRatio
  dsimp only
  rw [coord_inv hr,coord,scaledX,star]
  have he := rpow_le_rpow
    (show 0 ≤ 1/a * (StableHeat.F a ((y-x)/√r)/D*((f y-g y)/f y)) *
      (r^(-p a)*f y)^(1/a) by positivity)
    (rooted ha.1 hr hD hg hfg hv.le) hp.le
  rw [mul_rpow (by positivity) (by positivity),one_div a,
    rpow_inv_rpow (by positivity) hp.ne',mul_rpow (by positivity) (div_nonneg ho hD.le),
    rpow_inv_rpow hr.le hp.ne'] at he
  rw [one_div a]
  exact he

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.root_slope
#print axioms StableHeat.Growth.Sampling.exact_scale
#print axioms StableHeat.Growth.Sampling.charge_point

