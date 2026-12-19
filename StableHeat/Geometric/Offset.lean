import StableHeat.Geometric.Loss
import StableHeat.Heat.Primitive

/-! Passage from a trajectory on positive times to a bounded test flow.
The time argument is kept away from the singular terminal condition. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE Heat
variable {a η e B : ℝ} {u d : Surface} {f : ℝ → ℝ}

def offset (η x : ℝ) (u : Surface) : Surface := fun t y => u (max t 0 + η) (y-x)
def shape (e : ℝ) (f : ℝ → ℝ) : Surface := fun t y => t^(-e) * f (y/√t)

lemma shifted_P (η x : ℝ) (u : Surface) (s : ℝ) {t} (ht : 0 ≤ t) (y) :
    P s (offset η x u t) y = P s (u (t+η)) (y-x) := by
  simp only [P,offset,max_eq_left ht,sub_add_eq_add_sub]

lemma equation (h : Trajectory u (fun t y => -d t y)) (he : 0 < η) (x) :
    Duhamel (offset η x u) (offset η x d) := by
  intro t ht y
  have hi := h.increment he (r := t+η) (t := t+η)
    ⟨le_add_of_nonneg_left ht,le_rfl⟩ (y-x)
  have hj := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (back (fun t y => -d t y) (t+η) (y-x)) η
  rw [zero_add,hi] at hj
  have hk : (∫ r in (0:ℝ)..t, back (fun t y => -d t y) (t+η) (y-x) (r+η)) =
      -(J (offset η x d) t y) := by
    rw [intervalIntegral.integral_of_le ht,J,← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [back]
    rw [shifted_P _ _ _ _ hr.1.le,add_sub_add_right_eq_sub]
    simp only [P,integral_neg]
  rw [hk,back,back,sub_self,P_zero,add_sub_cancel_right] at hj
  rw [shifted_P _ _ _ _ le_rfl,zero_add,offset,max_eq_left ht]
  linarith

lemma field_shape (he : 0 ≤ e) (hη : 0 < η) (x : ℝ) (hf : Continuous f)
    (hb : 0 ≤ B) (h : ∀ y, |f y| ≤ B) :
    Field (offset η x (shape e f)) := by
  have hp t : 0 < max t 0 + η := add_pos_of_nonneg_of_pos (le_max_right _ _) hη
  have hc : Continuous (Function.uncurry (offset η x (shape e f))) := by
    change Continuous (fun p : ℝ × ℝ => (max p.1 0+η)^(-e) * f ((p.2-x)/√(max p.1 0+η)))
    exact (Continuous.rpow_const (by fun_prop) (fun _ => .inl (hp _).ne')).mul
      (hf.comp (Continuous.div (continuous_snd.sub continuous_const) (((continuous_fst.max continuous_const).add continuous_const).sqrt) (fun _ => (sqrt_pos.mpr (hp _)).ne')))
  refine ⟨hc.measurable,fun _ => hc.comp (continuous_const.prodMk continuous_id),
    fun _ => hc.comp (continuous_id.prodMk continuous_const),η^(-e)*B,
    mul_nonneg (rpow_nonneg hη.le _) hb,fun t y => ?_⟩
  rw [offset,shape,abs_mul,abs_of_pos (rpow_pos_of_pos (hp t) _)]
  exact mul_le_mul (rpow_le_rpow_of_nonpos hη (le_add_of_nonneg_left (le_max_right _ _))
    (neg_nonpos.mpr he)) (h _) (abs_nonneg _) (rpow_nonneg hη.le _)

lemma field_linear (ha : 1 < a) (hu : Field u) (hn : ∀ t y, 0 ≤ u t y) (hd : Field d) :
    Field (drift₂ a u d) := by
  have h := hu.power (sub_nonneg.mpr ha.le) hn
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨C,hC,hc⟩ := hd.bound
  refine ⟨(measurable_const.mul h.meas).mul hd.meas,fun t =>
    (continuous_const.mul (h.space t)).mul (hd.space t),fun y =>
    (continuous_const.mul (h.time y)).mul (hd.time y),|a| * B*C,by positivity,fun t y => ?_⟩
  exact Jet.abs_product (Jet.abs_product le_rfl (hb t y)) (hc t y)

end StableHeat.Geometric
