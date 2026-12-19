import checks.InitialNorm

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

def normalizedPath (a ε : ℝ) (g : ℝ → ℝ) (t x : ℝ) :=
  Form.Z * ε^(-Lambda a) * B a (pulse a ε) g t x

theorem w_as_gauged (he : 0 < ε) (ht : 0 < t) (a : ℝ) (g : ℝ → ℝ) :
    wScaled a ε g t = gauged a (normalizedPath a ε g) t := by
  funext z
  rw [gaussian_coordinates he ht,gauged,gauged,state,state,renorm,renorm,normalizedPath]
  ring

theorem upper_mehler (M : Model a) (he : 0 < ε) (ht : ε ≤ T/exp 1)
    (hg : Data g) (z) :
    exp (-(z^2)/2) * |wScaled a ε g T z| ≤
      exp (Lambda a) * mehlerC * (exp M.fee * Form.Z) := by
  have hs := he.trans_le ht
  have hp : 0 < T := by simpa using (lt_div_iff₀ (exp_pos _)).mp hs
  have hT := (last_unit hp (t := T/exp 1) rfl).2.1.le
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos a he).le,hg⟩
  obtain ⟨h,hh⟩ := norm_from_operator M he ht hg
  have hm : MemLp (gauged a (normalizedPath a ε g) (T/exp 1)) 2 m := by
    rw [← w_as_gauged he hs]; exact h
  have hb : ‖hm.toLp _‖ ≤ exp M.fee * Form.Z := by
    apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le Form.Z_pos.le)
    rw [norm_ae hm.coeFn_toLp,← w_as_gauged he hs,← norm_ae h.coeFn_toLp]
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  have hu : Killed (T/exp 1) T (rateAt a (pulse a ε) g) (normalizedPath a ε g) :=
    (H.B_killed hs hT).scale hs _
  rw [w_as_gauged he hp]
  exact (final_unit_estimate hp rfl hu (regular_regime H hs hT).rate hm z).trans
    (mul_le_mul_of_nonneg_left hb (by unfold mehlerC; positivity))

def normCeiling (M : Model a) :=
  max (Form.Z * (exp 1)^Lambda a) (exp (Lambda a) * mehlerC * (exp M.fee * Form.Z))

theorem ceiling_pos (M : Model a) : 0 < normCeiling M :=
  lt_max_of_lt_left (mul_pos Form.Z_pos (rpow_pos_of_pos (exp_pos _) _))

theorem w_ceiling (M : Model a) (he : 0 < ε) (ht : ε ≤ T) (hg : Data g) (z) :
    exp (-(z^2)/2) * |wScaled a ε g T z| ≤ normCeiling M := by
  rcases le_total ε (T/exp 1) with h|h
  · exact (upper_mehler M he h hg z).trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  have hp := he.trans_le ht
  have hh : T/ε ≤ exp 1 := by
    rw [div_le_iff₀ he,mul_comm]
    exact (div_le_iff₀ (exp_pos _)).mp h
  apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))).trans
  exact (w_direct M.toFrame he hp hg z).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (div_pos hp he).le hh M.lam.le) Form.Z_pos.le)

end StableHeat.Gap

#print axioms StableHeat.Gap.w_as_gauged
#print axioms StableHeat.Gap.upper_mehler
#print axioms StableHeat.Gap.ceiling_pos
#print axioms StableHeat.Gap.w_ceiling

