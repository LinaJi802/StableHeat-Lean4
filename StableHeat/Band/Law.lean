import StableHeat.Band.Pair

/-! Measure preservation and the exact selected intensity, using translation of the tail coordinate. -/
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


lemma window_integral (ha : a ∈ Ioo (1:ℝ) 2) (hZ : 0 < Z) (hc : 0 < c) (θ : ℝ)
    (hm : Measurable F) :
    (∫⁻ z in window a Z c θ, F z ∂nu a) = ENNReal.ofReal (factor a Z) *
      ∫⁻ v in Ioc 0 θ, F (quant a Z (c+v)) := by
  rw [← lintegral_indicator (mwindow ..),chart_integral ha hZ (hm.indicator (mwindow ..))]
  congr 1
  have hg : (∫⁻ v in Ioi (0:ℝ), (window a Z c θ).indicator F (quant a Z v)) =
      ∫⁻ v, (Ioc c (c+θ)).indicator (fun v => F (quant a Z v)) v := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun v => ?_
    rcases le_or_gt v 0 with hv|hv
    · rw [indicator_of_notMem (not_lt.mpr hv : v ∉ Ioi 0),
        indicator_of_notMem (show v ∉ Ioc c (c+θ) from fun h => (hc.trans h.1).not_ge hv)]
    rw [indicator_of_mem (show v ∈ Ioi 0 from hv)]
    simp only [indicator_apply,window,mem_ofPred_eq,quant_pos a hZ hv, true_and,
      chart_quant (zero_lt_one.trans ha.1) hZ hv]
  rw [hg,← lintegral_add_left_eq_self _ c,← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun v => ?_
  simp [indicator_apply]

lemma band_integral (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j) (hm : Measurable F) :
    (∫⁻ z in band a j, F z ∂nu a) = ENNReal.ofReal (factor a (radius a j)) *
      ((∫⁻ v in Ioc 0 (width a j), F (up a j v)) +
       (∫⁻ v in Ioc 0 (width a j), F (down a j v))) := by
  have ha' := zero_lt_one.trans ha.1
  rw [band,lintegral_union (mwindow ..) (disjoint_left.mpr ?_),
    window_integral ha (radius_pos ..) (left_pos a) _ hm,
    window_integral ha (radius_pos ..) (mid_pos ha') _ hm,mul_add]
  · rfl
  intro z hz hz'
  have hh := hz'.2.1
  unfold mid at hh
  linarith [hz.2.2,width_le ha' hl j,half_pos ha']

lemma flip_integral (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j) (hm : Measurable F) :
    (∫⁻ z in band a j, F (flip a j z) ∂nu a) = ∫⁻ z in band a j, F z ∂nu a := by
  have ha' := zero_lt_one.trans ha.1
  rw [band_integral ha hl j (F := fun z => F (flip a j z)) (hm.comp (mflip ..)),
    band_integral ha hl j hm,add_comm]
  exact congrArg (_ * ·) (congrArg₂ (· + ·)
    (setLIntegral_congr_fun measurableSet_Ioc fun v hv => congrArg F (flip_down ha' hv))
    (setLIntegral_congr_fun measurableSet_Ioc fun v hv => congrArg F (flip_up ha' hl hv)))

def intensityBand (a : ℝ) (j : ℕ) := factor a (radius a j)*(width a j+width a j)
lemma intensityBand_pos (ha : a ∈ Ioo (1:ℝ) 2) (j) : 0 < intensityBand a j :=
  mul_pos (factor_pos ha (radius_pos ..)) (add_pos (width_pos (zero_lt_one.trans ha.1) _)
    (width_pos (zero_lt_one.trans ha.1) _))

lemma band_mass (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (j) :
    nu a (band a j) = ENNReal.ofReal (intensityBand a j) := by
  have hp := (width_pos (zero_lt_one.trans ha.1) j).le
  rw [← setLIntegral_one,band_integral ha hl j measurable_const,setLIntegral_one,
    Real.volume_Ioc,sub_zero,← ENNReal.ofReal_add hp hp,
    ← ENNReal.ofReal_mul (factor_pos ha (radius_pos ..)).le]
  rfl

def rate (a : ℝ) := cAlpha a * half a / a
lemma rate_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < rate a :=
  div_pos (mul_pos (c_pos ha) (half_pos (zero_lt_one.trans ha.1))) (zero_lt_one.trans ha.1)

lemma rate_eq (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    weight a j * intensityBand a j * rarity a j = rate a := by
  have ha' := zero_lt_one.trans ha.1
  have hg := grid_pos j
  unfold weight intensityBand factor radius width rarity rate
  rw [← rpow_mul hg.le,show 3/(2*a)*(-a) = -(3/2) by field_simp]
  have he : grid j ^ (p₀ a) * grid j ^ (-(3/2):ℝ) * grid j ^ (1-Lambda a) * grid j ^ ρ₀ = 1 := by
    rw [← rpow_add hg,← rpow_add hg,← rpow_add hg,ρ,show p₀ a + -(3/2) + (1-Lambda a) +
      (Lambda a + 1/2 - p₀ a) = 0 by ring,rpow_zero]
  field_simp
  linear_combination 2 * cAlpha a * half a * he

end StableHeat.Selection

