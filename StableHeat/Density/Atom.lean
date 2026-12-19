import StableHeat.Spectral
import StableHeat.Density.Laplace

/-! The atom of the solution density at zero. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Topology Filter Heat Poisson Shooting
variable {a s L h x y : ℝ} {μ : State}

def infiniteTest (a s y x : ℝ) := s^(-p a)*F a ((x-y)/√s)

lemma infinite_data (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (y) :
    Data (infiniteTest a s y) := by
  have hm := (spectral.1 a ha).smooth.continuous
  have hn (x) : 0 ≤ infiniteTest a s y x :=
    mul_nonneg (rpow_nonneg hs.le _) ((spectral.1 a ha).positive _).le
  refine ⟨BB.of_nonneg (by unfold infiniteTest; fun_prop) hn
    (C := s^(-p a)*F a 0) (fun x => ?_),hn⟩
  rw [infiniteTest,F_eq ha]
  exact mul_le_mul_of_nonneg_left ((canonical a ha).le_center (canonical_even ha) _)
    (rpow_nonneg hs.le _)

lemma dirac_le_infinite (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s) (x y) :
    diracTest a L s y x ≤ infiniteTest a s y x := by
  rw [diracTest,infiniteTest,F_eq ha]
  exact (canonical a ha).dominates (canonical_even ha) hL hs _

lemma dirac_limit (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (x y) :
    Tendsto (fun n : ℕ => diracTest a n s y x) atTop (𝓝 (infiniteTest a s y x)) := by
  rw [infiniteTest,F_eq ha]
  have ht := (canonical a ha).point_limit (canonical_even ha) ((x-y)/√s)
  have hv := ht.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (rpow_pos_of_pos hs (γ a)))
  apply (hv.const_mul (s^(-p a))).congr'
  exact .of_forall fun _ => (point_scaling ha (Nat.cast_nonneg _) hs _).symm

lemma dirac_transform_limit (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (y : ℝ) :
    Tendsto (fun n : ℕ => transform (diracTest a n s y) μ) atTop
      (𝓝 (transform (infiniteTest a s y) μ)) := by
  obtain ⟨B,hb⟩ := (infinite_data ha hs y).bound
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.neg
  refine eval_limit μ (fun n => (dirac_data ha (Nat.cast_nonneg n) hs y).meas)
    (B := B) (fun n x => ?_) (fun x => dirac_limit ha hs x y)
  rw [abs_of_nonneg ((dirac_data ha (Nat.cast_nonneg n) hs y).nn _)]
  exact (dirac_le_infinite ha (Nat.cast_nonneg n) hs x y).trans ((le_abs_self _).trans (hb _))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma density_exp_int (h : Solution N μ X u) (hL : 0 ≤ L) (s y : ℝ) :
    Integrable (fun ω => exp (-(L*u s ω y))) P :=
  Integrable.of_bound ((measurable_const.mul (h.predictable.sample s y)).neg.exp).aestronglyMeasurable
    1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hL (h.nonneg _ _ _)))

theorem Solution.density_atom (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) :
    P.real {ω | u s ω y = 0} = transform (infiniteTest a s y) μ := by
  let A := {ω | u s ω y = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun (h.predictable.sample _ _) measurable_const
  have hv : Tendsto (fun n : ℕ => ∫ ω, exp (-(n*u s ω y)) ∂P) atTop
      (𝓝 (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (density_exp_int h (Nat.cast_nonneg n) s y).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (h.nonneg _ _ _))
    · rcases (h.nonneg s ω y).eq_or_lt with hz | hp
      · simp [A,← hz]
      · rw [indicator_of_notMem (show ω ∉ A from hp.ne')]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
  rw [integral_indicator_one hm] at hv
  exact tendsto_nhds_unique (hv.congr' (.of_forall fun n =>
    h.point_laplace ha hd (Nat.cast_nonneg n))) (dirac_transform_limit ha hd.1 y)

end StableHeat.SPDE
