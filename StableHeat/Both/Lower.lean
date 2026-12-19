import StableHeat.Both.Minor

/-! A uniform lower bound for the geometric prefactor once the smaller
average has a positive lower bound and the wider average is bounded. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric
open scoped ENNReal
variable {a η C b R B : ℝ} {f g : ℝ → ℝ}

def floorFactor (E : Ground a) (b B R : ℝ) := exp (-(B*R)/2)*(lowerG E*b)
lemma floor_pos (E : Ground a) (hb : 0 < b) (B R) : 0 < floorFactor E b B R :=
  mul_pos (exp_pos _) (mul_pos (lowerG_pos E) hb)

lemma floor_le (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hf : Slice f) (hg : Slice g) (hb : 0 < b) (hm : b ≤ minor f g)
    (hB : 0 < B) (hu : ∀ x, F a x ≤ B*K 2 x) (hw : wide f g ≤ R) :
    floorFactor E b B R ≤ prefactor E f g := by
  have h₁ := (mul_le_mul_of_nonneg_left (hm.trans (min_le_left _ _))
    (lowerG_pos E).le).trans (pair_G E hf)
  have h₂ := (mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _))
    (lowerG_pos E).le).trans (pair_G E hg)
  have hp := (mul_pos (lowerG_pos E) hb).le
  have hh : pair f (F a)+pair g (F a) ≤ B*R := by
    refine (add_le_add (pair_F ha hf hu) (pair_F ha hg hu)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hw hB.le
  apply mul_le_mul (exp_le_exp.mpr (by linarith)) _ hp (exp_pos _).le
  rw [← sqrt_mul_self hp]
  exact sqrt_le_sqrt (mul_le_mul h₁ h₂ hp (hp.trans h₁))

lemma square_lower (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (hC : 0 ≤ C) (h : Separated a η C) (hf : Slice f) (hg : Slice g)
    (hf' : 0 < pair f (G E)) (hg' : 0 < pair g (G E)) :
    ENNReal.ofReal (lowerF a ^ a * C * ∫ y, far a η f g y) ≤
      ∫⁻ z, ENNReal.ofReal (square E f g z) ∂spatial a := by
  have hi := far_budget ha.1 hf hg η
  have hc := mul_nonneg (rpow_nonneg (lowerF_pos ha).le a) hC
  rw [Geometric.spatial,lintegral_prod _ (msquare ha E hf hg).ennreal_ofReal.aemeasurable,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.scale hc).int (hi.scale hc).nn]
  exact lintegral_mono (far_point ha E hC h hf hg hf' hg')

theorem far_control (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hb : 0 < b)
    (R : ℝ) (he : 0 < η) (hl : η ≤ 1) :
    ∃ K > 0, ∀ f g, Slice f → Slice g → b ≤ minor f g → wide f g ≤ R →
      ENNReal.ofReal (b^(1-a) * ∫ y, far a η f g y) ≤ ENNReal.ofReal K * H E f g := by
  obtain ⟨C,hC,hc⟩ := separation ha he hl
  obtain ⟨B,hB,h₁⟩ := F_upper ha
  let D := floorFactor E b B R * (lowerF a^a*C)
  have hp : 0 < D := mul_pos (floor_pos _ hb _ _) (mul_pos (rpow_pos_of_pos (lowerF_pos ha) _) hC)
  refine ⟨_,div_pos (rpow_pos_of_pos hb (1-a)) hp,fun f g hf hg hm hw => ?_⟩
  have hn := (mul_pos (lowerG_pos E) hb).trans_le
    ((mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _)) (lowerG_pos E).le).trans (pair_G E hg))
  have hm' : 0 < pair f (G E) := (mul_pos (lowerG_pos E) hb).trans_le
    ((mul_le_mul_of_nonneg_left (hm.trans (min_le_left _ _)) (lowerG_pos E).le).trans (pair_G E hf))
  have hu : ENNReal.ofReal (D * ∫ y, far a η f g y) ≤ H E f g := by
    rw [H_formula E hm' hn]
    unfold D
    rw [mul_assoc,ENNReal.ofReal_mul (floor_pos _ hb _ _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (floor_le ha E hf hg hb hm hB h₁ hw))
      (square_lower ha E hC.le hc hf hg hm' hn)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hu (ENNReal.ofReal (b^(1-a)/D)))
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,div_mul_cancel₀ _ hp.ne']

end StableHeat.Both
