import checks.SameDataUpper
import checks.SameDataLower
import checks.CountableJumps

/-!
# Proposition 3.1, Step 3 of alpha_stable_revised

Run `bash verify-lean.sh` from the repository root. After the first build
you can recheck just this file with `bash verify-lean.sh --step3`.

I and J are the cutoff and full compensated integrals on the same noise,
respectively. Dᵢ(t) = J(t) - I(t). The constant in the isometry is C a.
Only the passage to the supremum introduces the factor four.
-/

noncomputable section
namespace Manuscript.Replacement
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ContDiff NNReal ENNReal
open StableHeat
universe u

open scoped StableHeat.Restart.Space in
/-- The left limit agrees with the state at Lebesgue almost every time. -/
theorem density_times {x : ℝ → State} (hx : IsCadlag x) :
    ∀ᵐ s ∂volume, x s = leftLim x s :=
  ae_iff.mpr ((Restart.countable_jumps hx).measure_zero _)

/-- The pointwise integrand of the difference, at a mark (s,y,z). -/
theorem step3_integrand {Ω : Type*} (a d t : ℝ) (v : Density Ω)
    (φ : ℝ → ℝ) (w : Ω) (s y z : ℝ) :
    full a v φ t w (s,y,z) - cut a d v φ t w (s,y,z) =
      if s ∈ Ioc 0 t then φ y * min (z * v s.toNNReal w y ^ (1/a)) d else 0 := by
  by_cases h : s ∈ Ioc 0 t
  · simp only [full,cut,h,ite_true,mul_assoc,← mul_sub]
    rw [mul_comm z]
    exact congrArg (φ y * ·) (Cut.J_error a (v s.toNNReal w y) d z)
  · simp [full,cut,h]

/-- Separate the terminal estimate from the maximal inequality, for any
solution of the cutoff equation. No second moments of I or J are assumed. -/
theorem step3_estimates
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
    {a d T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω}
    {φ : ℝ → ℝ} {I J : Process Ω}
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hT : 0 ≤ T)
    (hn : IsNoise a P 𝓕 N) (hx : Cutoff.Equation a d P 𝓕 N μ X v)
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hpair : Pair a d T P 𝓕 N v φ I J) :
    let Y := fun w => (J T w - I T w)^2
    let Z := fun w => (sSup ((fun t => |J t w - I t w|) '' Icc 0 T))^2
    let A := ∫ w, (∫ s in Ioc (0:ℝ) T, ∫ y, v s.toNNReal w y) ∂P
    let B := C a * d^(2-a) * size φ ^ 2 * A
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (J-I) s =ᵐ[P] P[(J-I) t | 𝓕 s.toNNReal]) ∧
    MemLp ((J-I) T) 2 P ∧ Integrable Y P ∧ Integrable Z P ∧
    A ≤ T * (μ.mass : ℝ) ∧
    (∫ w, Y w ∂P) ≤ B ∧
    B ≤ C a * size φ ^ 2 * T * (μ.mass : ℝ) * d^(2-a) ∧
    (∫ w, Z w ∂P) ≤ 4 * (∫ w, Y w ∂P) ∧
    (∫ w, Z w ∂P) ≤ 4 * C a * size φ ^ 2 * T * (μ.mass : ℝ) * d^(2-a) := by
  let R := bundle hn
  have hf : SPDE.Test φ := ⟨hs,hk⟩
  obtain ⟨hp, hw⟩ := real_equation R hx
  obtain ⟨F, hu, hb⟩ := hw.reading hp ha hd hT
  obtain ⟨hi,hj⟩ := (any_pair_iff R).mp hpair
  let G := Mesh.missing a d φ (fun t => v t.toNNReal)
  have hR : Poisson.IntegralOn R.extend.toNoise G T (J-I) :=
    Mesh.integral_subtract hj hi (fun _ _ => rfl)
  have hm := Mesh.missing_known a d hf.meas hu.pred
  let A := ∫ w, (∫ s in Ioc (0:ℝ) T, ∫ y, v s.toNNReal w y) ∂P
  have hmass : (∫ w, ‖F w‖ ∂P) = A := by
    refine integral_congr_ae ?_
    filter_upwards [hu.represents,hu.pos] with w hw hpos
    have hL := (L1.integrable_coeFn (F w)).congr hw.symm
    rw [L1.norm_eq_integral_norm]
    refine Eq.trans ?_ (integral_prod _ hL)
    apply integral_congr_ae
    filter_upwards [hw,hpos] with z hz hnonneg
    exact (Real.norm_of_nonneg hnonneg).trans hz.symm
  have he := Mesh.missing_energy ha hd hf.meas (HalfLine.supNorm_bound hf) hu
    (show Budget P (fun w => ‖F w‖) A from ⟨hb.nn,hb.int,hmass.le⟩)
  have h2 := (memLp_two_iff_integrable_sq
    (hm.segment 0 T).meas.aestronglyMeasurable).mpr he.int
  obtain ⟨hY, hIso⟩ := Mesh.integral_on_isometry hR hT hm h2
  have hmax := Mesh.doob_square hR hT hm h2
  rw [← hIso] at hmax
  have hA : A ≤ T * (μ.mass : ℝ) := hmass.symm.trans_le hb.le
  have hterm : (∫ w, (J-I) T w ^ 2 ∂P) ≤ C a * d^(2-a) * size φ ^ 2 * A := by
    rw [hIso]
    refine he.le.trans_eq ?_
    rw [Mesh.exact_error_constant]
    rfl
  have hB : C a * d^(2-a) * size φ ^ 2 * A ≤
      C a * size φ ^ 2 * T * (μ.mass : ℝ) * d^(2-a) := by
    have hc := Cut.err_pos ha hd
    rw [Mesh.exact_error_constant] at hc
    have hn' : 0 ≤ C a * d^(2-a) * size φ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hA hn').trans_eq (by ring)
  refine ⟨?_, hY, hY.integrable_sq, hmax.int, hA, hterm, hB, hmax.le, ?_⟩
  · intro s t hs hst ht
    have hc := Mesh.cost_of_square (hm.segment 0 T) h2
    have hinc (r : ℝ) (hr : r ∈ Icc 0 T) :
        Poisson.IsIntegral R.extend.toNoise False 0 r
          (Poisson.segmentField (Poisson.segmentField G 0 T) 0 r) ((J-I) r) := by
      apply (hc.integral_iff le_rfl hr.1).mp
      rw [Poisson.segment_iterate _ le_rfl hr.2]
      exact hR.fixed r hr
    exact hc.conditional (hinc s ⟨hs,hst.trans ht⟩) (hinc t ⟨hs.trans hst,ht⟩) hs hst
  exact (hmax.le.trans (mul_le_mul_of_nonneg_left (hterm.trans hB) (by norm_num))).trans_eq
    (by ring)

/-- Cross-check the mark integral, the invalid unit factor, the sufficient
factor four and convergence even for changing probability spaces. -/
theorem step3_constants :
    IsometryFactor ∧ ¬ ValidFactor.{0} 1 ∧ ValidFactor.{u} 4 ∧ VaryingSpaces.{u} :=
  ⟨identity,not_one,factor_four,varying_spaces⟩

end Manuscript.Replacement

#print axioms Manuscript.Replacement.density_times
#print axioms Manuscript.Replacement.step3_integrand
#print axioms Manuscript.Replacement.step3_estimates
#print axioms Manuscript.Replacement.step3_constants

