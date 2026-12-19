import checks.BackgroundDrift

/-! Space-time test in the reverse self-similar coordinates of Step 3.
The spatial drift in this generator has positive sign. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {φ ψ : ℝ → ℝ}

def coord (r x y : ℝ) := (y-x)/√r
def zoom (a r x : ℝ) (φ : ℝ → ℝ) (y : ℝ) := r^(-p a) * φ (coord r x y)
def gen (φ : ℝ → ℝ) (y : ℝ) := (deriv (deriv φ) y + y*deriv φ y)/2
def move (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) := gen φ y + p a*φ y

lemma time_coordinate (hr : 0 < t-s) (x y) :
    HasDerivAt (fun q => coord (t-q) x y) (coord (t-s) x y/(2*(t-s))) s := by
  have he := hasDerivAt_const s (y-x)
  have hh := ((hasDerivAt_id' s).const_sub t).sqrt hr.ne'
  have hp := Real.sqrt_pos_of_pos hr
  refine (he.div hh hp.ne').congr_deriv ?_
  dsimp only [coord]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

lemma time_zoom (hφ : Differentiable ℝ φ) (hr : 0 < t-s) (a x y) :
    HasDerivAt (fun q => zoom a (t-q) x φ y)
      ((t-s)^(-p a)/(t-s)*(p a*φ (coord (t-s) x y) +
        coord (t-s) x y * deriv φ (coord (t-s) x y) / 2)) s := by
  have hh := ((hasDerivAt_id' s).const_sub t).rpow_const (p := -p a) (.inl hr.ne')
  have he := (hφ _).hasDerivAt.comp s (time_coordinate hr x y)
  refine (hh.mul he).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [rpow_sub_one hr.ne']
  field_simp

lemma space_zoom (hφ : Differentiable ℝ φ) (a r x) :
    deriv (zoom a r x φ) = fun y => r^(-p a) *
      (deriv φ (coord r x y) * (1/√r)) := by
  funext y
  have hc : HasDerivAt (coord r x) (1/√r) y :=
    ((hasDerivAt_id' y).sub_const x).div_const _
  exact (((hφ _).hasDerivAt.comp y hc).const_mul _).deriv

lemma second_zoom (hφ : ContDiff ℝ 2 φ) (hr : 0 < r) (a x y) :
    deriv (deriv (zoom a r x φ)) y = r^(-p a)/r * deriv (deriv φ) (coord r x y) := by
  have h₀ := hφ.differentiable (by norm_num)
  have h₁ := (hφ.deriv' (n := 1)).differentiable (by norm_num)
  have hc : HasDerivAt (coord r x) (1/√r) y :=
    ((hasDerivAt_id' y).sub_const x).div_const _
  have he := ((((h₁ _).hasDerivAt.comp y hc).mul_const (1/√r)).const_mul (r^(-p a)))
  rw [space_zoom h₀]
  have hp := Real.sqrt_pos_of_pos hr
  refine he.deriv.trans ?_
  field_simp
  rw [Real.sq_sqrt hr.le]

theorem heat_zoom (hφ : ContDiff ℝ 2 φ) (hr : 0 < t-s) (a x y) :
    (t-s)^(p a+1) * (deriv (fun q => zoom a (t-q) x φ y) s +
      (1/2)*deriv (deriv (zoom a (t-s) x φ)) y) = move a φ (coord (t-s) x y) := by
  rw [(time_zoom (hφ.differentiable (by norm_num)) hr a x y).deriv,second_zoom hφ hr,
    move,gen,rpow_add_one hr.ne',rpow_neg hr.le]
  have hp := rpow_pos_of_pos hr (p a)
  field_simp
  ring

lemma zoom_bb (hφ : BB φ) (a r x) : BB (zoom a r x φ) := by
  obtain ⟨C,h⟩ := hφ.bound
  have hb : BB (fun y => φ (coord r x y)) :=
    ⟨hφ.meas.comp (show Measurable (coord r x) by unfold coord; fun_prop),C,fun y => h _⟩
  exact hb.scale _

lemma zoom_data (hφ : Data φ) (hr : 0 < r) (a x) : Data (zoom a r x φ) :=
  ⟨zoom_bb hφ.toBB _ _ _,fun _ => mul_nonneg (rpow_nonneg hr.le _) (hφ.nn _)⟩

def relative (a r x : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  φ (coord r x y) / StableHeat.F a (coord r x y)

lemma rel_meas (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ) (r x) :
    Measurable (relative a r x φ) := by
  have hc : Measurable (coord r x) := by unfold coord; fun_prop
  exact (hφ.comp hc).div ((Both.F_bb ha).meas.comp hc)

lemma rel_eq (ha : a ∈ Ioo (1:ℝ) 2) (r x φ y) :
    infiniteTest a r x y * relative a r x φ y = zoom a r x φ y := by
  change r^(-p a)*StableHeat.F a (coord r x y)*(φ _/StableHeat.F a (coord r x y)) = _
  rw [mul_assoc,mul_div_cancel₀ _ ((spectral.1 a ha).positive _).ne']
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.heat_zoom

