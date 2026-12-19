import StableHeat.SPDE.Fixed

/-!
# Extension from compact to bounded smooth tests

Only two spatial derivatives are bounded. Compact cutoffs are removed
before applying the time partition argument.
-/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Poisson
variable {B C s t a : ℝ} {φ ψ : ℝ → ℝ}

open scoped ContDiff in
structure Smooth (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  bounded : ∃ C ≥ 0, ∀ x, |φ x| ≤ C ∧ |deriv φ x| ≤ C ∧ |lap φ x| ≤ C

lemma Test.smooth (h : Test φ) : Smooth φ := by
  obtain ⟨A,hA⟩ := h.2.exists_bound_of_continuous h.1.continuous
  obtain ⟨B,hB⟩ := h.2.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp h.1).2.continuous
  obtain ⟨C,hC,hc⟩ := h.lap_bound
  refine ⟨h.1,max A (max B C),hC.trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun x => ?_⟩
  simp only [Real.norm_eq_abs] at hA hB
  exact ⟨(hA x).trans (le_max_left _ _),
    (hB x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hc x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

namespace Smooth
lemma diff (h : Smooth φ) : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp h.smooth).1
lemma diff' (h : Smooth φ) : Differentiable ℝ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth).2).1

lemma lap_cont (h : Smooth φ) : Continuous (lap φ) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth).2).2.continuous

lemma product_lap (hf : Smooth φ) (hg : Smooth ψ) (x : ℝ) :
    lap (φ * ψ) x = lap φ x * ψ x + 2*deriv φ x*deriv ψ x + φ x*lap ψ x := by
  have e : deriv (φ*ψ) = deriv φ * ψ + φ * deriv ψ :=
    funext fun y => deriv_mul (hf.diff y) (hg.diff y)
  rw [lap,e,deriv_add ((hf.diff' x).mul (hg.diff x)) ((hf.diff x).mul (hg.diff' x)),
    deriv_mul (hf.diff' x) (hg.diff x),deriv_mul (hf.diff x) (hg.diff' x),lap,lap]
  ring

lemma localized (_hf : Smooth φ) (x) :
    ∀ᶠ n : ℕ in atTop, (cutoff ((n:ℝ)+1) * φ) x = φ x ∧
      lap (cutoff ((n:ℝ)+1)*φ) x = lap φ x := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)]
    with n hn
  have h₁ : cutoff ((n:ℝ)+1)*φ =ᶠ[𝓝 x] φ := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |x| < (n:ℝ)+1 by linarith))] with y hy
    rw [Pi.mul_apply,cutoff_one (by positivity) (le_of_lt hy),one_mul]
  exact ⟨h₁.eq_of_nhds,h₁.deriv.deriv.eq_of_nhds⟩

lemma localization (hf : Smooth φ) :
    ∃ B ≥ 0, ∀ n : ℕ, ∀ x, |(cutoff ((n:ℝ)+1)*φ) x| ≤ B ∧
      |lap (cutoff ((n:ℝ)+1)*φ) x| ≤ B := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  obtain ⟨A,hA,hb⟩ := bump_test.smooth.bounded
  refine ⟨4*(A*C)+C,by positivity,fun n x => ?_⟩
  let R := (n:ℝ)+1
  have hr : 1 ≤ R := by unfold R; simp
  have hR := zero_lt_one.trans_le hr
  have e₀ : |cutoff R x| ≤ A := (hb _).1
  have e₁ : |deriv (cutoff R) x| ≤ A := by
    have e : deriv (cutoff R) x = deriv bump (x/R)*(1/R) :=
      ((bump_test.smooth.diff _).hasDerivAt.comp x ((hasDerivAt_id' x).div_const R)).deriv
    rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1/R)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hR).mpr hr)).trans (hb _).2.1
  have e₂ : |lap (cutoff R) x| ≤ A := by
    rw [cutoff_lap,abs_div,abs_of_nonneg (sq_nonneg R)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hr)).trans (hb _).2.2
  have ep {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ C) : |x*y| ≤ A*C := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA
  constructor
  · exact (ep e₀ (hc x).1).trans (by linarith only [hC,mul_nonneg hA hC])
  rw [(cutoff_test hR).smooth.product_lap hf x]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [mul_assoc (2:ℝ),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ep e₂ (hc x).1,ep e₁ (hc x).2.1,ep e₀ (hc x).2.2,hC]

end Smooth

lemma eval_limit (μ : State) {f : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, |f n x| ≤ B) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => eval μ (f n)) atTop (𝓝 (eval μ φ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => (hm n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb n x) (ae_of_all _ h)

variable {Ω : Type*} {X : Path Ω} {ω : Ω}

lemma along_limit (h : IsCadlag (fun t => X (max t 0) ω)) (hs : 0 ≤ s) (t)
    {f : ℕ → ℝ → ℝ} (hm : ∀ n, Continuous (f n)) (hb : ∀ n x, |f n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => ∫ r in Ioc s t, eval (X r ω) (f n)) atTop
      (𝓝 (∫ r in Ioc s t, eval (X r ω) φ)) := by
  refine tendsto_integral_of_dominated_convergence (fun r => B*mass (X r ω))
    (fun n => (along (eval_continuous (hm n) (hb n)) h hs t).aestronglyMeasurable)
    ((along_mass h hs t).const_mul _) ?_
    (ae_of_all _ fun r => eval_limit _ (fun n => (hm n).measurable) hb hl)
  exact fun n => ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact bound_eval _ (hb n)

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {u : Density Ω} {τ : ℕ → Ω → ℝ}

theorem Segment.smooth_fixed (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Smooth φ) (hp : ∀ y, 0 ≤ φ y) (hs : 0 ≤ s) (ht : s ≤ t) :
    Exponential a P ℱ s t (innovation X φ (τ n) s t) (compensator a X φ (τ n) s t) := by
  let _ := N.complete
  let f := fun k : ℕ => cutoff ((k:ℝ)+1)*φ
  have h₁ (k) : Test (f k) := by
    have e := cutoff_test (R := (k:ℝ)+1) (by positivity)
    exact ⟨e.1.mul hf.smooth,e.2.mul_right⟩
  have h₂ (k y) : 0 ≤ f k y := mul_nonneg (cutoff_nn _ _) (hp y)
  obtain ⟨B,hB,hb⟩ := hf.localization
  have h₃ (k y) : |f k y| ≤ B := (hb k y).1
  have h₄ (k y) : |lap (f k) y| ≤ B := (hb k y).2
  have h₅ (y) : Tendsto (fun k => f k y) atTop (𝓝 (φ y)) :=
    tendsto_const_nhds.congr' ((hf.localized y).mono fun _ he => he.1.symm)
  have h₆ (y) : Tendsto (fun k => lap (f k) y) atTop (𝓝 (lap φ y)) :=
    tendsto_const_nhds.congr' ((hf.localized y).mono fun _ he => he.2.symm)
  have ha' := (zero_lt_one.trans ha.1).le
  refine Exponential.limit (fun k => h.fixed ha hl he n (h₁ k) (h₂ k) hs ht)
    (fun k => compensator_bound ha' (h₁ k) (h₂ k) hB
      (fun y => (le_abs_self _).trans (h₃ k y)) hs hl h.cadlag n t) ?_ ?_
  · filter_upwards [h.cadlag] with ω hw
    have e (r) := eval_limit (X (min r (τ n ω)) ω) (fun k => (h₁ k).meas) h₃ h₅
    have hd := along_limit hw (le_min hs (hl.bounds n ω).1) (min t (τ n ω))
      (fun k => (h₁ k).lap_continuous) h₄ h₆
    exact ((e t).sub (e s)).sub (hd.const_mul (1/2))
  · filter_upwards [h.cadlag] with ω hw
    refine along_limit (B := B^a) (f := fun k x => f k x ^ a) hw
      (le_min hs (hl.bounds n ω).1) (min t (τ n ω))
      (fun k => (h₁ k).1.continuous.rpow_const (fun _ => .inr ha')) ?_
      (fun y => (h₅ y).rpow_const (.inr ha'))
    intro k y
    rw [abs_of_nonneg (rpow_nonneg (h₂ k y) _)]
    exact rpow_le_rpow (h₂ k y) ((le_abs_self _).trans (h₃ k y)) ha'

end StableHeat.SPDE
