import StableHeat.Density.Joint
import StableHeat.Density.Window
import StableHeat.Density.LogWidth
import StableHeat.Heat.Amplitude

/-! The divided difference used in (2.14)–(2.21). In particular the
source inequality (2.16) is proved in heat-transport form, with the
same 1/ε normalization as in the manuscript. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
variable {a b c d t s h τ η ε L : ℝ} {f g : ℝ → ℝ} {μ : State}

def perturbed (f g : ℝ → ℝ) (ε : ℝ) (z : ℝ) := f z + ε*g z

/-- (2.14). -/
def quotient (a ε : ℝ) (f g : ℝ → ℝ) (t z : ℝ) :=
  (functionV a (perturbed f g ε) t z - functionV a f t z)/ε

def quotientSource (a ε : ℝ) (f g : ℝ → ℝ) (t z : ℝ) :=
  -(functionV a (perturbed f g ε) t z ^ a - functionV a f t z ^ a)/ε

theorem test_values (μ : State) (b η y c h x : ℝ) :
    eval μ (fun z => b⁻¹ * heatTest η y z) = M η y μ / b ∧
    eval μ (heatTest (c*h) x) = M (c*h) x μ := by
  rw [eval_scale,← div_eq_inv_mul]
  exact ⟨rfl,rfl⟩

lemma perturbed_order (hg : Data g) (he : 0 < ε) (f : ℝ → ℝ) :
    ∀ z, f z ≤ perturbed f g ε z :=
  fun z => le_add_of_nonneg_right (mul_nonneg he.le (hg.nn z))

theorem quotient_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) (t z) :
    0 ≤ quotient a ε f g t z ∧ quotient a ε f g t z ≤ Heat.P t g z := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  have ho := perturbed_order hg he f
  refine ⟨div_nonneg (delta_nn ha hf hk ho t z) he.le,?_⟩
  have hh := delta_free ha hf hk ho t z
  simp only [perturbed,add_sub_cancel_left,P_scale] at hh
  exact (div_le_iff₀' he).mpr hh

theorem quotient_trajectory (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) :
    Trajectory (quotient a ε f g) (quotientSource a ε f g) ∧
      ∀ t z, quotientSource a ε f g t z ≤
        -a * functionV a f t z ^ (a-1) * quotient a ε f g t z := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  constructor
  · have hc : Amplitude (fun _ => ε⁻¹) (fun _ => 0) :=
      ⟨fun _ _ => hasDerivAt_const _ _,fun _ _ => continuousAt_const⟩
    have hh := (delta_traj ha hf hk).multiply hc
    unfold quotient quotientSource
    simpa only [delta,deltaSource,reaction,zero_mul,zero_add,
      neg_sub_neg,neg_sub,← div_eq_inv_mul] using! hh
  intro t z
  have hd := slope_convex ha.1 ((hf.sol ha t).nn z) (hf.ordered hk ha (perturbed_order hg he f) t z)
  unfold quotientSource quotient
  rw [← mul_div_assoc,neg_mul,neg_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg hd) he.le

/-- Equation (2.17). -/
theorem dirac_heat (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (hη : 0 < η) (z) :
    pointV a b⁻¹ η z = b⁻¹ * K η z -
      (∫ r in Ioc 0 η, Heat.P (η-r) (fun y => pointV a b⁻¹ r y ^ a) z) ∧
    pointV a b⁻¹ η z ≤ b⁻¹ * K η z := by
  have hm := point_mild ha (inv_pos.mpr hb).le
  exact ⟨hm.standard hη z,hm.within.le η hη z⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma quotient_eval (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g) (he : 0 < ε) (s μ) :
    ε * eval μ (quotient a ε f g s) =
      eval μ (functionV a (perturbed f g ε) s) - eval μ (functionV a f s) := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  unfold eval quotient
  rw [integral_div,integral_sub (hk.sol ha s).integrable (hf.sol ha s).integrable,
    mul_div_cancel₀ _ he.ne']

lemma laplace_difference (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (h : ∀ z, f z ≤ g z) (s μ) :
    transform (functionV a f s) μ - transform (functionV a g s) μ =
      exp (-eval μ (functionV a f s)) * (1 - exp (-eval μ (delta a f g s))) ∧
    transform (functionV a f s) μ - transform (functionV a g s) μ ≤ eval μ (delta a f g s) := by
  unfold transform eval delta
  have hi := (hf.sol ha s).integrable (μ := (μ : Measure ℝ))
  have hj := (hg.sol ha s).integrable (μ := (μ : Measure ℝ))
  rw [integral_sub hj hi]
  refine ⟨?_,exp_gap (eval_nn _ (hf.sol ha s).nn) (integral_mono hi hj (hf.ordered hg ha h s))⟩
  rw [mul_sub,mul_one,← exp_add,show ∀ x y : ℝ, -x + -(y-x) = -y by intros;ring]

/-- The full chain in (2.18), before passing to the right derivative. -/
theorem Solution.laplace_quotient (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (he : 0 < ε) (hs : 0 ≤ s) :
    let Z := quotient a ε f g s
    let A := exp (-eval μ (functionV a f s))
    let B := exp (-eval μ (functionV a (perturbed f g ε) s))
    (∫ w, exp (-eval (X s w) f) * ((1-exp (-(ε*eval (X s w) g)))/ε) ∂P) = (A-B)/ε ∧
    (A-B)/ε = A * ((1-exp (-(ε*eval μ Z)))/ε) ∧
    A * ((1-exp (-(ε*eval μ Z)))/ε) ≤ eval μ Z := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  have h₀ (w) : exp (-eval (X s w) f) * ((1-exp (-(ε*eval (X s w) g)))/ε) =
      (transform f (X s w) - transform (perturbed f g ε) (X s w))/ε := by
    rw [← mul_div_assoc,mul_sub,mul_one,← exp_add,show perturbed f g ε = fun z =>
      f z + ε*g z from rfl,transform,transform,eval_add _ hf.toBB (hg.toBB.scale _),eval_scale,neg_add]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp_rw [h₀]
    rw [integral_div,integral_sub (hX.transform_integrable hs hf.meas hf.nn)
      (hX.transform_integrable hs hk.meas hk.nn),hX.laplace ha hf hs,hX.laplace ha hk hs]
    rfl
  · rw [quotient_eval ha hf hg he,← mul_div_assoc,mul_sub,mul_one,← exp_add,
      show ∀ x y : ℝ, -x + -(y-x) = -y by intros;ring]
  rw [← mul_div_assoc,div_le_iff₀' he,quotient_eval ha hf hg he,mul_sub,mul_one,← exp_add,
    show ∀ x y : ℝ, -x + -(y-x) = -y by intros;ring]
  exact exp_gap (eval_nn _ (hf.sol ha s).nn)
    (integral_mono (hf.sol ha s).integrable (hk.sol ha s).integrable
      (hf.ordered hk ha (perturbed_order hg he f) s))

/-- Equation (2.19) when b has the indicated strictly positive lower bound. -/
theorem Solution.heat_first_moment (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) (hd : 0 < d) :
    ∃ C > 0, ∀ s ≥ τ, ∀ b ≥ d, ∀ η > 0, ∀ r > 0, ∀ x y,
      (∫ w, exp (-(M η y (X s w)/b)) * M r x (X s w) ∂P) ≤
        (∫ w, M r x (X s w) ∂P) ∧
      (∫ w, M r x (X s w) ∂P) = M (s+r) x μ ∧
      M (s+r) x μ ≤ mass μ/√(2*π*τ) ∧
      mass μ/√(2*π*τ) ≤ C*b^(1+q a (Lambda a)) := by
  have hq := (rates ha).2.2.1
  have hm := mass_nn μ
  refine ⟨(1+mass μ/√(2*π*τ))/d^(1+q a (Lambda a)),by positivity,?_⟩
  intro s hs b hb η hη r hr x y
  have hs' := hτ.trans_le hs
  have hp := hd.trans_le hb
  have hi := hX.eval_integrable hs'.le (heatTest_data hr x)
  refine ⟨?_,?_,?_,?_⟩
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ =>
      mul_nonneg (exp_pos _).le (M_nn hr _ _)) hi (ae_of_all _ fun _ =>
        mul_le_of_le_one_left (M_nn hr _ _)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (M_nn hη _ _) hp.le))))
  · have he : Heat.P s (heatTest r x) = heatTest (s+r) x := by
      ext z
      simpa only [one_mul,heatTest] using! heatTest_prop zero_le_one hr hs'.le z x
    unfold M
    rw [hX.mean ha (heatTest_data hr x) hs'.le,he]
  · have hu : ∀ z, heatTest (s+r) x z ≤ Form.Z / √τ := fun z =>
      (K_bound (add_pos hs' hr) _).trans
        (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos_of_pos hτ)
          (sqrt_le_sqrt (hs.trans (le_add_of_nonneg_right hr.le))))
    have he : mass μ/√(2*π*τ) = Form.Z/√τ*mass μ := by
      rw [sqrt_mul (show 0 ≤ 2*π from by positivity),Form.Z]; ring
    rw [he,← eval_one μ,← eval_scale]
    exact integral_mono (heatTest_data (add_pos hs' hr) x).integrable (integrable_const _)
      (fun z => by simpa using hu z)
  · have hi := rpow_le_rpow hd.le hb (show 0 ≤ 1+q a (Lambda a) by positivity)
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
      (le_trans (le_of_eq (div_mul_cancel₀ _ (rpow_pos_of_pos hd _).ne').symm)
        (mul_le_mul_of_nonneg_left hi (by positivity)))

/-- The window inequality (2.20), using win = 1/C and any uniform
upper bound D on the nonnegative difference. -/
theorem Solution.window_chain (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hh : 0 < h) (hb : 0 < b) (hl : 0 ≤ L)
    (hle : L*b ≤ 1/2) (x D : ℝ) :
    let f := fun y => L*heatTest h x y
    let g := fun y => b⁻¹*heatTest h x y
    let Z := delta a f g s
    let E := ∫ w, exp (-(L*M h x (X s w))) - exp (-(M h x (X s w)/b)) ∂P
    (∀ z, Z z ≤ D) →
      P.real {w | M h x (X s w) ∈ Ioc (b/2) b} * win ≤ E ∧
      E = transform (functionV a f s) μ - transform (functionV a g s) μ ∧
      E = transform (functionV a f s) μ * (1-exp (-eval μ Z)) ∧
      E ≤ eval μ Z ∧ eval μ Z ≤ D*mass μ := by
  let f := fun y => L*heatTest h x y
  let g := fun y => b⁻¹*heatTest h x y
  let A := {w | M h x (X s w) ∈ Ioc (b/2) b}
  have hf : Data f := (heatTest_data hh x).scale hl
  have hg : Data g := (heatTest_data hh x).scale (inv_pos.mpr hb).le
  have he : ∀ z, f z ≤ g z := fun z =>
    mul_le_mul_of_nonneg_right (coeff_le hb hle) ((heatTest_data hh x).nn z)
  have hi := hX.transform_integrable hs hf.meas hf.nn
  have hj := hX.transform_integrable hs hg.meas hg.nn
  have hE (w) : exp (-(L*M h x (X s w))) - exp (-(M h x (X s w)/b)) =
      transform f (X s w) - transform g (X s w) := by
    rw [transform,transform,M]
    unfold f g
    rw [eval_scale,eval_scale,← div_eq_inv_mul]
  dsimp only
  intro hD
  simp_rw [hE]
  constructor
  · have hA : MeasurableSet A := ((eval_meas_nn (heatTest_data hh x).meas (heatTest_data hh x).nn).comp
      ((hX.adapted _ hs).mono (ℱ.le _) le_rfl)) measurableSet_Ioc
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hA]
    refine integral_mono ((integrable_const _).indicator hA) (hi.sub hj) ?_
    intro w
    dsimp only
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw,transform,transform]
      unfold f g
      rw [eval_scale,eval_scale]
      exact window_lower hb hl hle hw
    rw [indicator_of_notMem hw]
    exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (integral_mono hf.integrable hg.integrable he)))
  rw [integral_sub hi hj,hX.laplace ha hf hs,hX.laplace ha hg hs]
  have hh' := laplace_difference ha hf hg he s μ
  refine ⟨rfl,hh'.1,hh'.2,?_⟩
  rw [← eval_one μ,← eval_scale]
  exact integral_mono (((hg.sol ha s).toBB.sub (hf.sol ha s).toBB).integrable (μ := (μ : Measure ℝ)))
    (integrable_const _) (fun z => by simpa using hD z)

/-- Both the minimum and the logarithmically widened Gaussian in (2.21). -/
theorem window_gaussian (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : 0 < b)
    (hle : b ≤ h^γ a) (hl : 0 ≤ L) (x z : ℝ) :
    let Z := delta a (fun y => L*heatTest h x y) (fun y => b⁻¹*heatTest h x y) h z
    Z ≤ min (((a-1)*h)^(-p a)) (b⁻¹*K (2*h) (z-x)) ∧
    Z ≤ heatCap a*h^(-p a)*exp (-((z-x)^2)/(4*h*logWidth a h b)) := by
  have hf := (heatTest_data hh x).scale hl
  have hg := (heatTest_data hh x).scale (inv_pos.mpr hb).le
  refine ⟨le_min ?_ ?_,delta_two ha hf hg hh hb hle x z (fun _ => rfl)⟩
  · rw [mul_rpow (sub_nonneg.mpr ha.1.le) hh.le]
    exact (sub_le_self _ ((hf.sol ha h).nn z)).trans (hg.universal ha hh z)
  · refine ((sub_le_self _ ((hf.sol ha h).nn z)).trans (hg.le ha h z)).trans_eq ?_
    rw [heatTest_prop (inv_pos.mpr hb).le hh hh.le,two_mul]

end StableHeat.SPDE
#print axioms StableHeat.SPDE.test_values
#print axioms StableHeat.SPDE.quotient_bounds
#print axioms StableHeat.SPDE.quotient_trajectory
#print axioms StableHeat.SPDE.dirac_heat
#print axioms StableHeat.SPDE.Solution.laplace_quotient

#print axioms StableHeat.SPDE.Solution.heat_first_moment
#print axioms StableHeat.SPDE.Solution.window_chain
#print axioms StableHeat.SPDE.window_gaussian

