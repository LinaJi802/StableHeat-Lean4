import StableHeat.Heat.Slopes
import StableHeat.Heat.PointLimit

/-! Qualitative identification of the infinite point-source limit. -/
noncomputable section
namespace StableHeat.Entrance
open Set Real MeasureTheory Filter Topology Heat
variable {a t s x y L A B R : ℝ} {f g : ℝ → ℝ} (P : Profile a)

/-- No rate or eigenvalue enters this definition. -/
def U (a t x : ℝ) := limUnder atTop fun L : ℝ => pointV a L t x

theorem tendsto_U (he : Function.Even P.F) (ht : 0 < t) (x) :
    Tendsto (fun L : ℝ => pointV a L t x) atTop (𝓝 (U a t x)) := by
  let u := fun L : ℝ => pointV a (max L 0) t x
  have hm : Monotone u := fun L M h =>
    point_mono P.range_a (le_max_right _ _) (max_le_max h le_rfl) ht x
  have hb : BddAbove (range u) := by
    refine ⟨P.selfsimilar t x,?_⟩
    rintro _ ⟨L,rfl⟩
    exact P.dominates he (le_max_right L _) ht x
  have h : Tendsto (fun L : ℝ => pointV a L t x) atTop (𝓝 (⨆ L, u L)) := by
    refine (tendsto_atTop_ciSup hm hb).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [show u L = pointV a (max L 0) t x from rfl,max_eq_left hL]
  unfold U
  rw [h.limUnder_eq]
  exact h

lemma U_upper (he : Function.Even P.F) (ht : 0 < t) (x) :
    U a t x ≤ P.selfsimilar t x := by
  apply le_of_tendsto (tendsto_U P he ht x)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  exact P.dominates he hL ht x

lemma le_U (he : Function.Even P.F) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    pointV a L t x ≤ U a t x := by
  apply ge_of_tendsto (tendsto_U P he ht x)
  filter_upwards [eventually_ge_atTop L] with M hM
  exact point_mono P.range_a hL hM ht x

lemma U_nonneg (he : Function.Even P.F) (ht : 0 < t) (x) : 0 ≤ U a t x :=
  ((point_mild P.range_a zero_le_one).nn _ ht _).trans (le_U P he zero_le_one ht x)

lemma U_data (he : Function.Even P.F) (ht : 0 < t) : Data (U a t) := by
  have hm : Measurable (U a t) := measurable_of_tendsto_metrizable
    (fun n => (pointV_data P.range_a (Nat.cast_nonneg (α:=ℝ) n) ht).meas)
    (tendsto_pi_nhds.mpr fun x => (tendsto_U P he ht x).comp tendsto_natCast_atTop_atTop)
  refine ⟨BB.of_nonneg hm (U_nonneg P he ht) (C:=t^(-p a)*P.F 0) (fun x =>
    (U_upper P he ht x).trans ?_),U_nonneg P he ht⟩
  exact mul_le_mul_of_nonneg_left (P.le_center he _) (rpow_nonneg ht.le _)

theorem U_scaling (he : Function.Even P.F) (ht : 0 < t) (x) :
    U a t x = t^(-p a)*U a 1 (x/√t) := by
  apply tendsto_nhds_unique (tendsto_U P he ht x)
  have h := (tendsto_U P he zero_lt_one (x/√t)).comp
    (tendsto_id.atTop_mul_const (rpow_pos_of_pos ht (γ a)))
  apply (h.const_mul (t^(-p a))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  exact (point_scaling P.range_a hL ht x).symm

theorem U_positive (he : Function.Even P.F) (x) : 0 < U a 1 x := by
  obtain ⟨B,hB,h⟩ := finite_lower P.range_a
  have hb := h 1 le_rfl x
  rw [finiteProfile,one_rpow] at hb
  exact (mul_pos hB (weight_pos x)).trans_le (hb.trans (le_U P he zero_le_one zero_lt_one x))

end StableHeat.Entrance
