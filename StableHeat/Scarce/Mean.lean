import StableHeat.Scarce.Laplace
import StableHeat.Stability.Density

/-! Convergence of a bounded density test for changing initial states. All spatial exceptional sets may be chosen for a whole sequence. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}


def flat (a d : ℝ) (μ : State) (L t x : ℝ) :=
  ∫ ω, flicker (L*Cut.density a d μ t ω x) ∂base a
def mainMean (R : Joint.Run a μ e) (L t x : ℝ) :=
  ∫ w, flicker (L*R.u t w x) ∂Joint.dist a

lemma flat_meas (a d μ L) : Measurable (fun v : ℝ × ℝ => flat a d μ L v.1 v.2) :=
  (flicker_ct.measurable.comp (measurable_const.mul
    (Cut.mdensity a d μ measurable_fst.fst measurable_snd measurable_fst.snd))
    ).stronglyMeasurable.integral_prod_right'.measurable

lemma mainMean_meas (R : Joint.Run a μ e) (L) :
    Measurable (fun v : ℝ × ℝ => mainMean R L v.1 v.2) :=
  (flicker_ct.measurable.comp (measurable_const.mul
    (R.pred_u.meas.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)))
    ).stronglyMeasurable.integral_prod_right'.measurable

lemma same_mean (R : Joint.Run a μ e) {d : ℕ → ℝ} (S : Joint.Run a μ d)
    (ht : 0 ≤ t) (x L) : mainMean R L t x = mainMean S L t x := by
  let f := fun v : State × ℝ => flicker (L*v.2)
  have hf : Measurable f := flicker_ct.measurable.comp (measurable_const.mul measurable_snd)
  exact (integral_map (R.observe_meas ht x).aemeasurable hf.aestronglyMeasurable).symm.trans
    ((congrArg (fun ρ => ∫ p, f p ∂ρ) (R.same_observation S ht x)).trans
      (integral_map (S.observe_meas ht x).aemeasurable hf.aestronglyMeasurable))

lemma flat_converges (R : Joint.Run a μ e) (hx : R.observed t x) (hL : 0 ≤ L) :
    Tendsto (fun n => flat a (e n) μ L t x) atTop (𝓝 (mainMean R L t x)) := by
  by_contra h
  obtain ⟨E,hE,he⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop he
  let U := Joint.Run.build R.ha μ (d := e ∘ φ) (fun _ => R.hd _) (R.vanishes.comp hφ.tendsto_atTop)
  have hp : U.observed t x := ⟨hx.1,fun n => hx.2 (φ n)⟩
  let f := fun v : ℝ => flicker (L*v)
  have hf : Continuous f := flicker_ct.comp (continuous_const.mul continuous_id')
  have hv : Tendsto (fun n => flat a (e (φ n)) μ L t x) Loeb.L (𝓝 (mainMean U L t x)) := by
    refine ((U.point hp).map hf).expect (fun n => hf.measurable.comp
      ((Cut.predictable a (e (φ n)) μ).sample _ _))
      (hf.measurable.comp (U.pred_u.sample _ _)) (C := 1) fun n ω => ?_
    have hn := mul_nonneg hL (Cut.density_nn a (e (φ n)) μ t ω x)
    exact (abs_of_nonneg (flicker_nn hn)).trans_le (flicker_le hn)
  rw [same_mean U R hx.1.le] at hv
  obtain ⟨n,hn⟩ := (hv.eventually hE).exists
  exact hbad n hn

lemma flat_int (a d μ t x) (hL : 0 ≤ L) :
    Integrable (fun ω => flicker (L*Cut.density a d μ t ω x)) (base a) := by
  refine Integrable.of_bound (flicker_ct.measurable.comp
    (((Cut.predictable a d μ).sample t x).const_mul _)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  have hn := mul_nonneg hL (Cut.density_nn a d μ t ω x)
  rw [norm_eq_abs,abs_of_nonneg (flicker_nn hn)]
  exact flicker_le hn

lemma exp_dev (hx : 0 ≤ x) (hy : 0 ≤ y) : |exp (-x)-exp (-y)| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))),abs_of_nonpos (sub_nonpos.mpr h)]
    exact (exp_gap hx h).trans_eq (neg_sub _ _).symm
  rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonneg (sub_nonneg.mpr h),neg_sub]
  exact exp_gap hy h

lemma flicker_dev (hL : 0 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |flicker (L*x)-flicker (L*y)| ≤ 3*L*|x-y| := by
  have hh := mul_nonneg hL hx
  have hh' := mul_nonneg hL hy
  rw [flicker,flicker,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (((add_le_add (exp_dev hh hh')
    (exp_dev (mul_nonneg two_pos.le hh) (mul_nonneg two_pos.le hh')))).trans (le_of_eq ?_))
  rw [← mul_sub (2:ℝ),← mul_sub L,abs_mul (2:ℝ),abs_mul L,abs_of_nonneg hL,abs_of_pos (two_pos : (0:ℝ)<2)]
  ring

lemma mixed_mean (R : Joint.Run a μ e) (hm : Tendsto u atTop (𝓝 μ)) (ht : 0 < t)
    (hL : 0 ≤ L) :
    ∀ᵐ x, Tendsto (fun n => flat a (e n) (u n) L t x) atTop (𝓝 (mainMean R L t x)) := by
  filter_upwards [R.ae_observed ht,Cut.density_stability R.ha R.hd hm ht] with x hx hu
  have hh := flat_converges R hx hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => flat a (e n) μ L t x - 3*L*(∫ ω, |Cut.density a (e n) (u n) t ω x -
      Cut.density a (e n) μ t ω x| ∂base a))
    (h := fun n => flat a (e n) μ L t x + 3*L*(∫ ω, |Cut.density a (e n) (u n) t ω x -
      Cut.density a (e n) μ t ω x| ∂base a)) ?_ ?_ ?_ ?_
  · simpa using hh.sub (hu.const_mul (3*L))
  · simpa using hh.add (hu.const_mul (3*L))
  all_goals
    intro n
    have he : |flat a (e n) (u n) L t x - flat a (e n) μ L t x| ≤
        3*L*(∫ ω, |Cut.density a (e n) (u n) t ω x - Cut.density a (e n) μ t ω x| ∂base a) := by
      rw [flat,flat,← integral_sub (flat_int _ _ _ _ _ hL) (flat_int _ _ _ _ _ hL),
        ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _)
        (((Cut.density_budget R.ha (R.hd n) (u n) ht x).int.sub
          (Cut.density_budget R.ha (R.hd n) μ ht x).int).abs.const_mul _) ?_)
      exact ae_of_all _ fun _ => flicker_dev hL (Cut.density_nn ..) (Cut.density_nn ..)
    linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

end StableHeat.Selection
