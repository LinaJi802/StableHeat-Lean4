import checks.LowerLiminf

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Hölder in the form used after formula (4.17). The two functions
are densities of finite measures, and may vanish on arbitrary sets. -/

def dual (a : ℝ) := 1-1/a
lemma dual_pos (ha : 1 < a) : 0 < dual a :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr ha)

lemma dual_mul (ha : 1 < a) : dual a * a = a-1 := by
  rw [dual,sub_mul,one_mul,div_mul_cancel₀ _ (zero_lt_one.trans ha).ne']

lemma power_mem (ha : 0 < a) (hf : Integrable f) (hn : ∀ᵐ y, 0 ≤ f y) :
    MemLp (fun y => (f y)^a⁻¹) (ENNReal.ofReal a) volume := by
  rw [← integrable_norm_rpow_iff (hf.aemeasurable.pow_const _).aestronglyMeasurable
    (by simp [ha]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.le]
  exact hf.congr (hn.mono fun _ hy =>
    (by dsimp only; rw [Real.norm_of_nonneg (rpow_nonneg hy _),rpow_inv_rpow hy ha.ne']))

theorem mixed_powers (ha : 1 < a) (hf : Integrable f) (hg : Integrable g)
    (hn : ∀ᵐ y, 0 ≤ f y) (hm : ∀ᵐ y, 0 ≤ g y) :
    Integrable (fun y => (f y)^(1/a)*(g y)^(dual a)) ∧
    (∫ y, (f y)^(1/a)*(g y)^(dual a)) ≤ (∫ y, f y)^(1/a)*(∫ y, g y)^(dual a) := by
  let q := (dual a)⁻¹
  have hp := zero_lt_one.trans ha
  have hq : 0 < q := inv_pos.mpr (dual_pos ha)
  have hd : q⁻¹ = dual a := inv_inv _
  have ha' : Real.HolderConjugate a q :=
    Real.holderConjugate_iff.mpr ⟨ha,by rw [hd,dual,one_div]; ring⟩
  have hi := power_mem hp hf hn
  have hj := power_mem hq hg hm
  have := ha'.ennrealOfReal
  rw [← hd,one_div]
  refine ⟨hi.integrable_mul hj,?_⟩
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg ha'
    (hn.mono fun _ hy => rpow_nonneg hy _) (hm.mono fun _ hy => rpow_nonneg hy _) hi hj
  rw [integral_congr_ae (hn.mono fun _ hy => rpow_inv_rpow hy hp.ne'),
    integral_congr_ae (hm.mono fun _ hy => rpow_inv_rpow hy hq.ne'),one_div,one_div] at hu
  exact hu

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.dual_mul
#print axioms StableHeat.Growth.Sampling.mixed_powers

