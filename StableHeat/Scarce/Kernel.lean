import StableHeat.Scarce.Limit

/-! Spatial integral of the parabolic inverse power, by scaling around its center. -/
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


def shape (B y : ℝ) := max 1 |y| ^ (-B)
def distance (t x : ℝ) := max (√|t|) |x|
def kernel (B t x y : ℝ) := distance t (y-x) ^ (-B)
def unit (B : ℝ) := ∫ y, shape B y
def site := Ioc (-1/4:ℝ) (1/4)
lemma msite : MeasurableSet site := measurableSet_Ioc

lemma shape_int (hB : 1 < B) : Integrable (shape B) := by
  let f := (Ioi (1:ℝ)).indicator (fun x => x^(-B))
  have hf : Integrable f := (integrableOn_Ioi_rpow_of_lt
    (by linarith only [hB] : -B < -1) zero_lt_one).integrable_indicator measurableSet_Ioi
  let g := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hg : Integrable g := (integrableOn_const (by simp : volume (Icc (-1:ℝ) 1) ≠ ∞)).integrable_indicator
    measurableSet_Icc
  refine (hg.add (hf.add hf.comp_neg)).congr (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply,shape,f,g]
  rcases lt_or_ge y (-1) with h|h
  · rw [indicator_of_notMem (show y ∉ Icc (-1:ℝ) 1 from fun hh => h.not_ge hh.1),
      indicator_of_notMem (show y ∉ Ioi (1:ℝ) by simp; linarith),
      indicator_of_mem (show -y ∈ Ioi (1:ℝ) by simp; linarith),
      abs_of_neg (by linarith),max_eq_right (by linarith),zero_add,zero_add]
  rcases lt_or_ge 1 y with h'|h'
  · rw [indicator_of_notMem (show y ∉ Icc (-1:ℝ) 1 from fun hh => h'.not_ge hh.2),
      indicator_of_mem (show y ∈ Ioi (1:ℝ) from h'),
      indicator_of_notMem (show -y ∉ Ioi (1:ℝ) by simp; linarith),
      abs_of_pos (by linarith),max_eq_right h'.le,zero_add,add_zero]
  rw [indicator_of_mem (show y ∈ Icc (-1:ℝ) 1 from ⟨h,h'⟩),
    indicator_of_notMem (show y ∉ Ioi (1:ℝ) from not_lt.mpr h'),
    indicator_of_notMem (show -y ∉ Ioi (1:ℝ) by simp; linarith),
    max_eq_left (abs_le.mpr ⟨h,h'⟩),add_zero,add_zero,one_rpow]

lemma unit_nn (B) : 0 ≤ unit B :=
  integral_nonneg fun _ => rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

lemma distance_nn (s x) : 0 ≤ distance s x := le_trans (abs_nonneg x) (le_max_right _ _)
lemma distance_pos (ht : 0 < t) (x) : 0 < distance t x :=
  lt_of_lt_of_le (sqrt_pos_of_pos (abs_pos.mpr ht.ne')) (le_max_left _ _)
lemma kernel_nn (B t x y) : 0 ≤ kernel B t x y := rpow_nonneg (distance_nn ..) _
lemma kernel_bound (hB : 0 ≤ B) (ht : 0 < t) (x y) : kernel B t x y ≤ (√t)^(-B) := by
  unfold kernel distance
  rw [abs_of_pos ht]
  exact rpow_le_rpow_of_nonpos (sqrt_pos_of_pos ht) (le_max_left _ _) (neg_nonpos.mpr hB)

lemma kernel_scale (B) (ht : 0 < t) (x y) :
    kernel B t x y = (√t)^(-B)*shape B ((y-x)/√t) := by
  have hs := sqrt_pos_of_pos ht
  rw [kernel,distance,abs_of_pos ht,shape,← mul_rpow hs.le
      (zero_le_one.trans (le_max_left _ _)),mul_max_of_nonneg _ _ hs.le,mul_one,abs_div,
    abs_of_pos hs,mul_div_cancel₀ _ hs.ne']

lemma kernel_budget (hB : 1 < B) (ht : 0 < t) (x) :
    Budget volume (kernel B t x) (unit B*t^((1-B)/2)) := by
  have hs := sqrt_pos_of_pos ht
  rw [funext (kernel_scale B ht x)]
  refine ⟨ae_of_all _ fun y => (kernel_nn _ _ _ _).trans_eq (kernel_scale B ht x y),
    (((shape_int hB).comp_div hs.ne').comp_sub_right x).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self (fun y => shape B (y/√t)) x,
    Measure.integral_comp_div,abs_of_pos hs,smul_eq_mul]
  rw [unit,show (1-B)/2 = 1/2 + (1/2)*(-B) by ring,rpow_add ht,rpow_mul ht.le,
    ← sqrt_eq_rpow]
  exact le_of_eq (by ring)

lemma site_budget (hB : 1 < B) (ht : 0 < t) (x) :
    Budget (volume.restrict site) (kernel B t x) (unit B*t^((1-B)/2)) := by
  have h := kernel_budget hB ht x
  exact ⟨ae_restrict_of_ae h.nn,h.int.integrableOn,(setIntegral_le_integral h.int h.nn).trans h.le⟩

end StableHeat.Selection
