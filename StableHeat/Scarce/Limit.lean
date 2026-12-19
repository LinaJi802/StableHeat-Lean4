import StableHeat.Scarce.Mean

/-! Upper bound for the limiting density test after restarting at any measure of bounded mass. -/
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


lemma flat_mem (a d μ) (hL : 0 ≤ L) (t x) : flat a d μ L t x ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun ω => flicker_nn (mul_nonneg hL (Cut.density_nn ..))),
    (integral_mono (flat_int _ _ _ _ _ hL) (integrable_const 1) (fun ω =>
      flicker_le (mul_nonneg hL (Cut.density_nn ..)))).trans_eq (by simp)⟩

lemma main_mem (R : Joint.Run a μ e) (hL : 0 ≤ L) (t x) :
    mainMean R L t x ∈ Icc (0:ℝ) 1 := by
  have hv w := mul_nonneg hL (R.u_nn t w x)
  exact ⟨integral_nonneg (fun w => flicker_nn (hv w)),
    (integral_mono_of_nonneg (ae_of_all _ fun w => flicker_nn (hv w))
      (integrable_const 1) (ae_of_all _ fun w => flicker_le (hv w))).trans_eq (by simp)⟩

lemma main_gap (R : Joint.Run a μ e) (hL : 0 ≤ L)
    (hx : DensityPoint (Joint.Q a) R.state R.field t x) :
    mainMean R L t x ≤ transform (diracTest a L t x) μ - transform (infiniteTest a t x) μ := by
  let S := R.solution
  let f := fun v : State × ℝ => flicker (L*v.2)
  have hf : Measurable f := flicker_ct.measurable.comp (measurable_const.mul measurable_snd)
  have hh : mainMean R L t x = ∫ w, flicker (L*R.field t w x) ∂Joint.Q a := by
    have hm := ((S.adapted t hx.1.le).mono ((Joint.F a).le _) le_rfl).prodMk
      (S.predictable.sample t x)
    exact (integral_map (R.observe_meas hx.1.le x).aemeasurable hf.aestronglyMeasurable).symm.trans
      ((congrArg (fun ρ => ∫ p, f p ∂ρ) (R.room_observation hx.1.le x).symm).trans
        (integral_map hm.aemeasurable hf.aestronglyMeasurable))
  have hm := measurableSet_lt (measurable_const (a := 0)) (S.predictable.sample t x)
  rw [hh,← S.positive_laplace R.ha hx hL,← integral_indicator hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => flicker_nn
    (mul_nonneg hL (S.nonneg ..))) ((density_exp_int S hL t x).indicator hm) ?_
  filter_upwards with w
  by_cases h : 0 < R.field t w x
  · rw [indicator_of_mem (show w ∈ {w | 0 < R.field t w x} from h)]
    exact sub_le_self _ (exp_pos _).le
  have he := le_antisymm (le_of_not_gt h) (S.nonneg t w x)
  simp [he,flicker]

def Thin (a k B C : ℝ) : Prop :=
  ∀ {μ : State} {e : ℕ → ℝ} (R : Joint.Run a μ e), mass μ ≤ B → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ᵐ v ∂spacetime, v.1 ≤ 1 →
      mainMean R (pulse a ε) v.1 v.2 ≤ C*(ε^ρ a (Lambda a)*v.1^(-ρ a (Lambda a)-k))

lemma thin (ha : a ∈ Ioo (1:ℝ) 2) (hk : k ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) :
    ∃ C > 0, Thin a k B C := by
  obtain ⟨C,hC,h⟩ := uniform_laplace ha hk hB
  refine ⟨max C 1,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro μ e R hm ε he
  filter_upwards [R.solution.density_point] with v hx ht
  have hl := pulse_pos a he.1
  have hv := hx.1
  rcases le_total ε v.1 with hu | hu
  · exact (main_gap R hl.le hx).trans ((h μ hm ε he.1 v.1 hu v.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
        (rpow_pos_of_pos he.1 _).le (rpow_pos_of_pos hv _).le)))
  refine (main_mem R hl.le _ _).2.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _) ?_)
  rw [sub_eq_add_neg (-ρ₀),rpow_add hv,rpow_neg hv.le ρ₀,← mul_assoc,← div_eq_mul_inv]
  exact one_le_mul_of_one_le_of_one_le
    ((one_le_div (rpow_pos_of_pos hv _)).mpr (rpow_le_rpow hv.le hu (rates ha).1.le))
    (one_le_rpow_of_pos_of_le_one_of_nonpos hv ht (neg_nonpos.mpr hk.1.le))

end StableHeat.Selection
