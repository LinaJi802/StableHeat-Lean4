import checks.RelaxationViaBarrier

/-! The rescaled solution with data F + b exp(-δ x²) in Step 4. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def broad (δ y : ℝ) := exp (-δ*y^2)
def plusTest (a b δ y : ℝ) := StableHeat.F a y + b*broad δ y
def enlarged (a b δ θ x : ℝ) :=
  exp (p a*θ)*functionV a (plusTest a b δ) (exp θ-1) (exp (θ/2)*x)
def period (δ b : ℝ) := log (1+spreadTime δ⁻¹ * log b)

lemma core_data (ha : a ∈ Ioo (1:ℝ) 2) : Data (StableHeat.F a) :=
  ⟨Both.F_bb ha,fun y => ((spectral.1 a ha).positive y).le⟩

lemma broad_halo (δ : ℝ) : broad δ = halo δ⁻¹ := by
  funext y
  rw [broad,halo,div_inv_eq_mul]
  ring_nf

lemma plus_data (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ) :
    Data (plusTest a b δ) := by
  have hf : Data (broad δ) := by
    rw [broad_halo]
    exact ⟨halo_bb (by positivity),fun _ => (halo_pos _ _).le⟩
  exact (core_data ha).add (hf.scale hb)

lemma plus_envelope (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ A > 0, ∀ b ≥ 1, ∀ y, plusTest a b δ y ≤ A*b*halo δ⁻¹ y := by
  obtain ⟨C,hc,hu⟩ := (spectral.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  refine ⟨C+1,by positivity,fun b hb y => ?_⟩
  have h₁ : StableHeat.F a y ≤ C * broad δ y :=
    (hu _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hd.2]) (sq_nonneg y))) hc.le)
  have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hb)
    (show 0 ≤ broad δ y from (exp_pos _).le)
  rw [plusTest,← broad_halo]
  linarith only [h₁,h₂]

lemma sqrt_clock (t : ℝ) : √(exp t) = exp (t/2) := by
  rw [Real.sqrt_eq_rpow,← exp_mul]
  ring_nf

lemma enlarged_eq (a b δ θ x : ℝ) :
    enlarged a b δ θ x = relax a (plusTest a b δ) (exp θ-1) x := by
  rw [enlarged,relax,add_sub_cancel,← exp_mul,mul_comm θ,sqrt_clock]

lemma enlarged_initial (a b δ x : ℝ) :
    enlarged a b δ 0 x = plusTest a b δ x := by
  rw [enlarged,mul_zero,zero_div,exp_zero,sub_self,one_mul,one_mul,functionV_nonpos le_rfl]

lemma enlarged_ge (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ)
    (ht : 0 ≤ t) (x) : StableHeat.F a x ≤ enlarged a b δ t x := by
  have hs : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  have he : infiniteTest a 1 0 = StableHeat.F a := by
    funext y
    simp [infiniteTest]
  have h₁ := (infinite_data ha zero_lt_one 0).ordered (plus_data ha hb hd) ha
    (by rw [he];exact fun y => le_add_of_nonneg_right (mul_nonneg hb (exp_pos _).le))
    (exp t-1) (exp (t/2)*x)
  rw [profile_step ha zero_lt_one 0 hs,sub_add_cancel,infiniteTest,sub_zero,
    sqrt_clock,mul_div_cancel_left₀ _ (exp_pos _).ne'] at h₁
  rw [enlarged]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  rw [← mul_assoc,← exp_mul,← exp_add,show p a*t+t*(-p a)=0 by ring,exp_zero,one_mul]

theorem gw_tail (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ C > 0, ∀ b > exp 1, ∀ x, enlarged a b δ (period δ b) x ≤ C * exp (-(5/16)*x^2) := by
  obtain ⟨A,hA,hu⟩ := plus_envelope ha hd
  have hδ := inv_pos.mpr hd.1
  refine ⟨offsetCap a δ⁻¹ A,offsetCap_pos ha hδ hA.le,fun b hb x => ?_⟩
  have hp := (exp_pos _).trans hb
  have hl := (lt_log_iff_exp_lt hp).mpr hb
  have hv : 0 < log b := zero_lt_one.trans hl
  have ht : 1 ≤ b := (one_le_exp_iff.mpr zero_le_one).trans hb.le
  rw [enlarged_eq,period,exp_log (by unfold spreadTime; positivity),add_sub_cancel_left]
  exact relaxation_by_shift ha (plus_data ha hp.le hd.1) hδ hp hl.le hA.le (hu b ht) x

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.enlarged_initial
#print axioms StableHeat.Growth.Sampling.enlarged_ge
#print axioms StableHeat.Growth.Sampling.gw_tail
