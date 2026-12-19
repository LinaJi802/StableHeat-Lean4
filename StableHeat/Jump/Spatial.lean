import StableHeat.Jump.Integrands

/-! The physical jump majorant as an integrable function of space. -/
noncomputable section
namespace StableHeat.Jump
open Set Real Filter Topology MeasureTheory SPDE Bands
variable {a b k h x : ℝ} {f g : ℝ → ℝ}

lemma factor_le (ha : 1 < a) (hb : 0 ≤ b) (hk : b ≤ k) : factor a b k ≤ b^(1-a) := by
  rcases hb.eq_or_lt with h₀|hb'
  · rw [← h₀,factor]; simp [zero_rpow (sub_ne_zero.mpr ha.ne)]
  have hp := hb'.trans_le hk
  rw [factor_eq a b hp]
  refine (mul_le_of_le_one_left (rpow_nonneg hp.le (1-a)) ?_).trans
    (rpow_le_rpow_of_nonpos hb' hk (sub_nonpos.mpr ha.le))
  exact pow_le_one₀ (div_nonneg hb hp.le) ((div_le_one hp).mpr hk)

lemma minus_eq (a) (hh : 0 < h) (x f g y) :
    |minus a h x f g y|^a = heatTest h x y^a * coeff a (f y) (g y) := by
  rw [minus,abs_mul,abs_of_pos (heat_pos hh _ _),mul_rpow (heat_pos hh _ _).le (abs_nonneg _)]
  rfl

lemma minus_le (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    |minus a h x f g y|^a ≤ weight a h x f g y := by
  rw [minus_eq _ hh]
  exact mul_le_mul_of_nonneg_left (coeff_sum ha (hf.nn _) (hg.nn _))
    (rpow_nonneg (heat_pos hh _ _).le _)

namespace Tune
variable (q : Tune) {U V : ℝ}

lemma multiplier_le (ha : 1 < a) (hu : 0 ≤ U) (d z : ℝ) :
    q.multiplier a d U z ≤ q.σ U^(1-a) := factor_le ha (q.σ_nn hu) (reach_ge _ _ _)

lemma scalar_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    0 ≤ q.scalar a h x f g y := mul_nonneg (rpow_nonneg (abs_nonneg _) _)
      (q.multiplier_nn _ _ _ (A_nn hh hf.nn hg.nn _))

lemma S_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    0 ≤ q.S a h x f g := integral_nonneg (q.scalar_nn a hh hf hg _)

lemma scalar_bound (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget volume (q.scalar a h x f g)
      (q.σ (A h x f g)^(1-a) * (Both.cap a*heatPow a h*A h x f g)) := by
  have hu := A_nn hh hf.nn hg.nn x
  refine ((weight_budget ha hh hf hg x).scale
    (rpow_nonneg (q.σ_nn hu) (1-a))).mono
    (q.mscalar a measurable_const measurable_const (Geometric.mconst hf.meas)
      (Geometric.mconst hg.meas) measurable_id')
    (ae_of_all _ (q.scalar_nn _ hh hf hg _)) (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_comm]
  exact mul_le_mul (minus_le ha hh hf hg x y) (q.multiplier_le ha hu _ _)
    (q.multiplier_nn _ _ _ hu) (weight_nn _ hh hf hg _ _)

lemma charge_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    0 ≤ᵐ[Geometric.spatial a] q.charge a h x f g := by
  have hu := A_nn hh hf.nn hg.nn x
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp
  exact q.rem_nn _ _ hu (add_nonneg hu (mul_nonneg (plus_nn _ hh hf hg _ _) hp.le))

lemma J_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    0 ≤ q.J a h x f g := integral_nonneg_of_ae (q.charge_nn a hh hf hg _)

lemma charge_zero (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (hA : A h x f g = 0) :
    q.charge a h x f g =ᵐ[Geometric.spatial a] 0 := by
  have hp : a⁻¹ ≠ 0 := by have := zero_lt_one.trans ha; positivity
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (A_zero hh hf hg hA)] with p h
  simp [charge,localRem,minus,plus,Dynkin.root,h.1,h.2,zero_rpow hp]

lemma S_zero (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (hA : A h x f g = 0) :
    q.S a h x f g = 0 := by
  have hu := (q.scalar_bound ha hh hf hg x).le
  rw [hA,mul_zero,mul_zero] at hu
  exact le_antisymm hu (q.S_nn _ hh hf hg _)

end Tune
end StableHeat.Jump
