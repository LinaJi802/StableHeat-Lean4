import StableHeat.Band.Quantile

/-! The two parts of the selected mark band are paired by the half-period shift of tail quantiles. -/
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

variable {Z θ v : ℝ} {F : ℝ → ℝ≥0∞}


def left (a : ℝ) := (2:ℝ)^(-a)
def half (a : ℝ) := (1-left a)/2
def mid (a : ℝ) := left a + half a
def top (a : ℝ) := left a + half a/2
def gap (a : ℝ) := (top a)^(-a)⁻¹ - (mid a)^(-a)⁻¹
def radius (a : ℝ) (j : ℕ) := grid j ^ (3/(2*a))
def width (a : ℝ) (j : ℕ) := half a/2 * grid j ^ (1-Lambda a)
def weight (a : ℝ) (j : ℕ) := grid j ^ (p₀ a)

lemma left_pos (a) : 0 < left a := rpow_pos_of_pos two_pos _
lemma half_pos (ha : 0 < a) : 0 < half a := by
  unfold half left; exact div_pos (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos ha))) two_pos
lemma mid_pos (ha : 0 < a) : 0 < mid a := add_pos (left_pos a) (half_pos ha)
lemma top_pos (ha : 0 < a) : 0 < top a := add_pos (left_pos a) (div_pos (half_pos ha) two_pos)
lemma half_end (a) : mid a + half a = 1 := by unfold mid half; ring
lemma gap_pos (ha : 0 < a) : 0 < gap a :=
  sub_pos.mpr (rpow_lt_rpow_of_neg (top_pos ha)
    (by unfold top mid; linarith [half_pos ha]) (by rw [inv_neg]; exact neg_neg_of_pos (inv_pos.mpr ha)))
lemma radius_pos (a j) : 0 < radius a j := rpow_pos_of_pos (grid_pos _) _
lemma width_pos (ha : 0 < a) (j) : 0 < width a j :=
  mul_pos (div_pos (half_pos ha) two_pos) (rpow_pos_of_pos (grid_pos _) _)
lemma width_le (ha : 0 < a) (hl : Lambda a < 1) (j) : width a j ≤ half a/2 :=
  mul_le_of_le_one_right (div_pos (half_pos ha) two_pos).le
    (rpow_le_one (grid_pos _).le (grid_le _) (sub_nonneg.mpr hl.le))
lemma weight_pos (a j) : 0 < weight a j := rpow_pos_of_pos (grid_pos _) _
lemma weight_le (ha : a ∈ Ioo (1:ℝ) 2) (j) : weight a j ≤ 1 :=
  rpow_le_one (grid_pos _).le (grid_le _) (zero_le_one.trans (one_lt_p ha).le)
lemma radius_lim (ha : 0 < a) : Tendsto (radius a) atTop (𝓝 0) := by
  simpa only [radius,zero_rpow (by positivity : 3/(2*a) ≠ 0)] using!
    (grid_lim.rpow_const (p := 3/(2*a)) (.inr (by positivity)))

def window (a Z c θ : ℝ) := {z | 0 < z ∧ chart a Z z ∈ Ioc c (c+θ)}
def band (a : ℝ) (j : ℕ) :=
  window a (radius a j) (left a) (width a j) ∪ window a (radius a j) (mid a) (width a j)
def offset (a Z z : ℝ) := if chart a Z z ≤ mid a then chart a Z z - left a else chart a Z z - mid a
def high (a : ℝ) (j : ℕ) (z : ℝ) :=
  quant a (radius a j) (left a + offset a (radius a j) z)
def low (a : ℝ) (j : ℕ) (z : ℝ) :=
  quant a (radius a j) (mid a + offset a (radius a j) z)
def flip (a : ℝ) (j : ℕ) (z : ℝ) :=
  if chart a (radius a j) z ≤ mid a then low a j z else high a j z

lemma mchart (a Z) : Measurable (chart a Z) := by unfold chart; fun_prop
lemma mquant (a Z) : Measurable (quant a Z) := by unfold quant; fun_prop
lemma mwindow (a Z c θ) : MeasurableSet (window a Z c θ) :=
  (measurableSet_Ioi (a := (0:ℝ))).inter ((measurableSet_Ioc (a := c) (b := c+θ)).preimage (mchart a Z))
lemma mband (a j) : MeasurableSet (band a j) := (mwindow ..).union (mwindow ..)
lemma moffset (a Z) : Measurable (offset a Z) :=
  Measurable.ite (measurableSet_le (mchart ..) measurable_const)
    ((mchart ..).sub_const _) ((mchart ..).sub_const _)
lemma mhigh (a j) : Measurable (high a j) :=
  (mquant ..).comp (measurable_const.add (moffset ..))
lemma mlow (a j) : Measurable (low a j) :=
  (mquant ..).comp (measurable_const.add (moffset ..))
lemma mflip (a j) : Measurable (flip a j) :=
  Measurable.ite (measurableSet_le (mchart ..) measurable_const) (mlow ..) (mhigh ..)

end StableHeat.Selection

