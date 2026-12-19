import checks.ConfinedScore

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

def initialScore (H : Bounds) (a L η : ℝ) (J : ℕ) (d : ℝ) (μ : State) (v : ℝ × ℝ) :=
  ∫⁻ ω, ENNReal.ofReal (bare H a L η J v.2 (Cut.state a d μ v.1 ω)
    (Cut.density a d μ v.1 ω v.2)) ∂base a

lemma score_change (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    {v : ℝ × ℝ} (hv : v ∈ box) (hR : screensTails μ B R) (H L η J) :
    initialScore H a L η J d μ v ≤ projected (restrictRule H L η J R) a d μ v + B := by
  let U := restrictRule H L η J R
  let A := escapeSet a d μ v.1 R
  have hm : MeasurableSet A := escape_meas ..
  refine le_trans ?_ (add_le_add le_rfl (escape_bound ha hd (box_time hv) hR))
  have hA : (∫⁻ ω, flag (ω ∈ A) ∂base a) = base a (escapeSet a d μ v.1 R) :=
    flag_integral (I := fun ω => ω ∈ A) _ hm
  rw [← hA,projected,
    ← lintegral_add_right _ (mflag (I := fun ω => ω ∈ A) hm)]
  apply lintegral_mono_ae
  filter_upwards [wipe_ae a v.1] with ω hω
  by_cases h : ω ∈ A
  · rw [yes h]
    exact ((ENNReal.ofReal_le_ofReal (taper_range ..).2).trans_eq
      ENNReal.ofReal_one).trans le_add_self
  rw [no h,add_zero,rating,hω,preserve_grade h]

theorem total_change (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hR : screensTails μ B R) (H L η J) :
    (∫⁻ v in box, initialScore H a L η J d μ v ∂spacetime) ≤
      scoreMean (restrictRule H L η J R) a d μ + B := by
  refine (setLIntegral_mono' box_meas
    (fun _ hv => score_change ha hd hv hR H L η J)).trans ?_
  rw [lintegral_add_right _ measurable_const,setLIntegral_const]
  exact add_le_add le_rfl (mul_le_of_le_one_right' box_unit)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.score_change
#print axioms StableHeat.Selection.Randomized.total_change

