import StableHeat.Both.Mark
import StableHeat.Bands.Zone

/-! Gaussian envelopes and pairings at the reference scale. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric
variable {a h c : ℝ} {f g : ℝ → ℝ}

def lowerF (a : ℝ) := (γ a)^p a / Form.Z
def lowerG (E : Ground a) := denom E / Form.Z

lemma lowerF_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < lowerF a :=
  div_pos (rpow_pos_of_pos (gamma_pos ha) _) Form.Z_pos
lemma lowerG_pos (E : Ground a) : 0 < lowerG E := div_pos (denom_pos _) Form.Z_pos

lemma K_one (x) : K 1 x = Form.Z * weight x := by simp [K,weight]
lemma K1_pos (x) : 0 < K 1 x := K_pos zero_lt_one x
lemma K1_bound (x) : K 1 x ≤ Form.Z := by simpa using K_bound zero_lt_one x
lemma Kc_bb (hc : 0 < c) : BB (K c) := by simpa using K_bb hc 0

lemma F_lower (ha : a ∈ Ioo (1:ℝ) 2) (x) : lowerF a * K 1 x ≤ F a x := by
  rw [lowerF,K_one,← mul_assoc,div_mul_cancel₀ _ Form.Z_pos.ne']
  exact (spectral.1 a ha).lower_bound _

lemma G_lower (E : Ground a) (x) : lowerG E * K 1 x ≤ G E x := by
  have h : 1 ≤ E.ψ x := by
    apply one_le_exp_iff.mpr
    exact intervalIntegral.integral_nonneg (abs_nonneg _) (fun t _ => E.bounds.nonneg _ (abs_nonneg _))
  rw [lowerG,K_one,← mul_assoc,div_mul_cancel₀ _ Form.Z_pos.ne',G_eq,Shooting.Ground.H]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (weight_pos _).le h) (denom_pos _).le

lemma K_upper {B : ℝ} (hb : 0 < B) (he : ∀ x, f x ≤ B*exp (-(3/8)*x^2)) :
    ∃ C > 0, ∀ x, f x ≤ C*K 2 x := by
  have hp : 0 < Form.Z / √2 := div_pos Form.Z_pos (by positivity)
  refine ⟨_,div_pos hb hp,fun x => (he x).trans ?_⟩
  rw [K,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [sq_nonneg x])) hb.le

lemma F_upper (ha : a ∈ Ioo (1:ℝ) 2) : ∃ C > 0, ∀ x, F a x ≤ C*K 2 x := by
  obtain ⟨C,hC,h⟩ := (spectral.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  exact K_upper hC h
lemma G_upper (E : Ground a) : ∃ C > 0, ∀ x, G E x ≤ C*K 2 x := by
  obtain ⟨C,hC,h⟩ := G_gaussian E (d := 3/8) (by norm_num) (by norm_num)
  exact K_upper hC h

lemma G_bb (E : Ground a) : BB (G E) := by
  obtain ⟨C,_,h⟩ := G_bound E
  exact ⟨(G_cont E).measurable,C,h⟩

lemma F_bb (ha : a ∈ Ioo (1:ℝ) 2) : BB (F a) := by
  refine BB.of_nonneg (spectral.1 a ha).smooth.continuous.measurable
    (fun x => ((spectral.1 a ha).positive x).le) (C := F a 0) ?_
  rw [F_eq ha]
  exact (Shooting.canonical a ha).le_center (Shooting.canonical_even ha)

def bar (f : ℝ → ℝ) := pair f (K 1)
def sum (f g : ℝ → ℝ) := bar f + bar g
def difference (f g : ℝ → ℝ) := bar f - bar g
def wide (f g : ℝ → ℝ) := pair f (K 2)+pair g (K 2)
def bothF (a : ℝ) (f g : ℝ → ℝ) := pair f (F a) + pair g (F a)

lemma bar_nn (hf : Slice f) : 0 ≤ bar f := hf.pair_nn fun x => (K1_pos x).le
lemma sum_nn (hf : Slice f) (hg : Slice g) : 0 ≤ sum f g := add_nonneg (bar_nn hf) (bar_nn hg)
lemma wide_nn (hf : Slice f) (hg : Slice g) : 0 ≤ wide f g :=
  add_nonneg (hf.pair_nn fun _ => (K_pos (by norm_num) _).le)
    (hg.pair_nn fun _ => (K_pos (by norm_num) _).le)

lemma pair_G (E : Ground a) (hf : Slice f) : lowerG E * bar f ≤ pair f (G E) := by
  rw [bar,pair,pair,← integral_const_mul]
  refine integral_mono ((hf.integral (Kc_bb zero_lt_one)).const_mul _) (hf.integral (G_bb E)) ?_
  intro y
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (G_lower E y) (hf.nn _)

lemma pair_F (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (h : ∀ x, F a x ≤ c*K 2 x) :
    pair f (F a) ≤ c*pair f (K 2) := by
  rw [pair,pair,← integral_const_mul]
  refine integral_mono (hf.integral (F_bb ha)) ((hf.integral (Kc_bb (by norm_num))).const_mul _) ?_
  intro y
  dsimp only
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h y) (hf.nn _)

end StableHeat.Both
