import StableHeat.Geometric.Offset
import StableHeat.Density.Atom

/-! The ground state has unit norm in the standard Gaussian space.
The resulting test pair is a nonlinear profile and a solution of the
linearized equation in the sense of heat trajectories. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE Heat Shooting
variable {a η T : ℝ}
abbrev Ground (a : ℝ) := Shooting.Ground (W a) (Lambda a)

def denom (E : Ground a) := (√(Form.normSq E.ψ))⁻¹
def G (E : Ground a) (x : ℝ) := weight x * E.unit x
def V (a : ℝ) := shape (p a) (F a)
def U (E : Ground a) := shape (Lambda a + 1/2) (G E)

lemma denom_pos (E : Ground a) : 0 < denom E :=
  inv_pos.mpr (sqrt_pos.mpr E.mass_pos)
lemma G_pos (E : Ground a) (x) : 0 < G E x := mul_pos (weight_pos x) (E.unit_pos x)
lemma G_eq (E : Ground a) (x) : G E x = denom E * E.H x := by
  unfold G denom Shooting.Ground.unit Shooting.Ground.H
  ring
lemma G_cont (E : Ground a) : Continuous (G E) := by
  rw [show G E = _ from funext (G_eq E)]
  exact continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (E.dH x).continuousAt)

lemma G_gaussian (E : Ground a) {d : ℝ} (hd : 0 < d) (ht : d < 1/2) :
    ∃ C > 0, ∀ x, G E x ≤ C*exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := E.gaussian hd ht
  refine ⟨denom E * C,mul_pos (denom_pos E) hC,fun x => ?_⟩
  rw [G_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (denom_pos E).le

lemma G_bound (E : Ground a) : ∃ C > 0, ∀ x, |G E x| ≤ C := by
  obtain ⟨C,hc,h⟩ := G_gaussian E (d := 1/4) (by norm_num) (by norm_num)
  refine ⟨C,hc,fun x => ?_⟩
  rw [abs_of_pos (G_pos _ _)]
  exact (h x).trans (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))

lemma time_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < Lambda a + 1/2 :=
  add_pos ((gamma_pos ha).trans (Lambda_bounds ha).1) (by norm_num)

lemma V_trajectory (ha : a ∈ Ioo (1:ℝ) 2) :
    Trajectory (V a) (fun t y => -drift₁ a (V a) t y) := by
  unfold V
  rw [F_eq ha]
  exact (canonical a ha).trajectory (canonical_even ha)

lemma U_trajectory (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) :
    Trajectory (U E) (fun t y => -drift₂ a (V a) (U E) t y) := by
  have hb : Form.Bounded (W a) := by rw [W_eq ha]; exact Form.profile_bounded _ (canonical_even ha)
  have he : Function.Even (W a) := by
    rw [W_eq ha]; exact (canonical a ha).W_even (canonical_even ha)
  have H : Trajectory (U E) (fun r x => -(W a (x/√r)/r * U E r x)) := by
    have hu : U E = fun r x => denom E * r^(-(Lambda a+1/2)) * E.H (x/√r) := by
      funext t y
      rw [U,shape,G_eq]; ring
    rw [hu]
    exact (E.H_stationary hb he).pure _
  apply H.replace
  intro t ht y
  rw [drift₂,linear,V,shape,factor_power ha.1 ht ((spectral.1 a ha).positive _).le,W]
  ring

lemma inputs (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (he : 0 < η) (x) :
    Inputs a (offset η x (V a)) (offset η x (U E)) := by
  have hf := (spectral.1 a ha).positive
  have hp t := add_pos_of_nonneg_of_pos (le_max_right t 0) he
  have hn t y : 0 ≤ offset η x (V a) t y :=
    mul_nonneg (rpow_nonneg (hp _).le _) (hf _).le
  have hm t y : 0 ≤ offset η x (U E) t y :=
    mul_nonneg (rpow_nonneg (hp _).le _) (G_pos E _).le
  have h₁ : Field (offset η x (V a)) := by
    refine field_shape (zero_le_one.trans (one_lt_p ha).le) he x
      (spectral.1 a ha).smooth.continuous (hf 0).le (fun y => ?_)
    rw [abs_of_pos (hf y),F_eq ha]
    exact (canonical a ha).le_center (canonical_even ha) _
  obtain ⟨C,hC,hc⟩ := G_bound E
  have h₂ : Field (offset η x (U E)) := field_shape (time_pos ha).le he x (G_cont E) hC.le hc
  exact ⟨⟨h₁,h₁.power (zero_le_one.trans ha.1.le) hn,hn,equation (V_trajectory ha) he _⟩,
    ⟨h₂,field_linear ha.1 h₁ hn h₂,hm,equation (U_trajectory ha E) he _⟩⟩

end StableHeat.Geometric
