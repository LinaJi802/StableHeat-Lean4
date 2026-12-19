import StableHeat.Weight.Duality

/-! The pointwise Jensen gap is exactly the spatial average of the
convexity remainder. All linear terms have integral zero. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
variable (q : Tune) {h x : ℝ} {f g : ℝ → ℝ}

def value (f g : ℝ → ℝ) (x : ℝ) := q.φ (f x-g x) (f x+g x)
def smoothed (h x : ℝ) (f g : ℝ → ℝ) := q.φ (D h x f g) (A h x f g)
def excess (h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  heatTest h x y * q.rem (D h x f g) (A h x f g) (f y-g y) (f y+g y)
def gap (h x : ℝ) (f g : ℝ → ℝ) := av h x (value q f g)-smoothed q h x f g

lemma value_le (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (x) :
    value q f g x ≤ f x+g x :=
  (q.φ_le _ (add_nonneg (hf x) (hg x))).trans (sub_sum (hf x) (hg x))
lemma value_slice (hf : Slice f) (hg : Slice g) : Slice (value q f g) := by
  have hm : Measurable (value q f g) := q.mφ (hf.meas.sub hg.meas) (hf.meas.add hg.meas)
  refine ⟨hm,fun _ => q.φ_nn _ _,(hf.int.add hg.int).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ value q f g x from q.φ_nn _ _)]
  exact value_le q hf.nn hg.nn _
lemma smoothed_slice (hh : 0 < h) (hf : Slice f) (hg : Slice g) :
    Slice (fun x => smoothed q h x f g) :=
  value_slice q (av_slice hf hh) (av_slice hg hh)
lemma excess_nn (hh : 0 < h) (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (x y) :
    0 ≤ excess q h x f g y := mul_nonneg (heat_pos hh _ _).le
      (q.rem_nn _ _ (A_nn hh hf hg _) (add_nonneg (hf _) (hg _)))

def fluct (h x : ℝ) (f : ℝ → ℝ) (y : ℝ) := f y * heatTest h x y - av h x f * heatTest h x y
lemma fluct_int (hh : 0 < h) (hf : Slice f) (x) : Integrable (fluct h x f) :=
  (hf.integral (heatTest_data hh x).toBB).sub ((K_integrable hh x).const_mul (av h x f))
lemma fluct_zero (hh : 0 < h) (hf : Slice f) (x) : (∫ y, fluct h x f y) = 0 := by
  have hk : Integrable (heatTest h x) := K_integrable hh x
  unfold fluct
  rw [integral_sub (hf.integral (heatTest_data hh x).toBB) (hk.const_mul _),
    integral_const_mul,show (∫ y, heatTest h x y) = 1 from K_mass hh x,mul_one]
  exact sub_self _

def linear (h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  q.grad (D h x f g) (A h x f g) (fluct h x f y-fluct h x g y) (fluct h x f y+fluct h x g y)
lemma linear_zero (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Integrable (linear q h x f g) ∧ (∫ y, linear q h x f g y) = 0 := by
  have hi := fluct_int hh hf x
  have hj := fluct_int hh hg x
  unfold linear Tune.grad
  refine ⟨((hi.sub hj).const_mul _).add ((hi.add hj).const_mul _),?_⟩
  have hp : Integrable (fun y => fluct h x f y+fluct h x g y) := hi.add hj
  rw [integral_add ((hi.sub' hj).const_mul _) (hp.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub hi hj,integral_add hi hj,fluct_zero hh hf,fluct_zero hh hg]
  ring

lemma excess_formula (h x f g) :
    excess q h x f g = fun y =>
      value q f g y * heatTest h x y - smoothed q h x f g * heatTest h x y - linear q h x f g y := by
  funext y
  unfold excess value smoothed linear Tune.rem Tune.grad D A fluct
  ring

theorem jensen (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Integrable (excess q h x f g) ∧ (∫ y, excess q h x f g y) = gap q h x f g := by
  have hi := (value_slice q hf hg).integral (heatTest_data hh x).toBB
  have hj : Integrable (fun y => smoothed q h x f g * heatTest h x y) :=
    (K_integrable hh x).const_mul _
  obtain ⟨hl,hz⟩ := linear_zero q hh hf hg x
  rw [excess_formula]
  refine ⟨(hi.sub hj).sub hl,?_⟩
  dsimp only
  rw [integral_sub (hi.sub' hj) hl,integral_sub hi hj,hz,sub_zero,integral_const_mul,
    show (∫ y, heatTest h x y) = 1 from K_mass hh x,mul_one]
  rfl

lemma gap_nn (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) : 0 ≤ gap q h x f g :=
  (integral_nonneg (excess_nn q hh hf.nn hg.nn x)).trans_eq (jensen q hh hf hg x).2

end StableHeat.Physical
