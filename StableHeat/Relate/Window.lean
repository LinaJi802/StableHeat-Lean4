import StableHeat.Mixing.Gap

/-! Middle third of an interval in log scale. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


structure Window (h l : ℝ) where
  s : ℝ
  t : ℝ
  z : ℝ
  hh : 0 < h
  hl : 0 < l
  pos : z ∈ Ioc (0:ℝ) 1
  hs : h ≤ s
  st : s ≤ t
  tl : t ≤ l
  left : h/s = z
  mid : s/t = z
  right : t/l = z
  eqn : h/l = z^(3:ℝ)

lemma window (hh : 0 < h) (hl : h ≤ l) : Nonempty (Window h l) := by
  have hp := hh.trans_le hl
  let z := (h/l)^((1:ℝ)/3)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := rpow_le_one (by positivity) ((div_le_one hp).mpr hl) (by norm_num)
  have he : h/l = z^(3:ℝ) := by unfold z; rw [← rpow_mul (by positivity)]; norm_num
  have h₁ : h = z*(z*(z*l)) := by
    rw [rpow_ofNat] at he
    rw [(div_eq_iff hp.ne').mp he]; ring
  refine ⟨z*(z*l),z*l,z,hh,hp,⟨hz,hz'⟩,?_,?_,?_,?_,?_,?_,he⟩
  · rw [h₁]; exact mul_le_of_le_one_left (by positivity) hz'
  · exact mul_le_of_le_one_left (by positivity) hz'
  · exact mul_le_of_le_one_left hp.le hz'
  · exact (div_eq_iff (by positivity)).mpr h₁
  · exact mul_div_cancel_right₀ _ (by positivity)
  · exact mul_div_cancel_right₀ _ hp.ne'

namespace Window
variable (I : Window h l)
def err (a : ℝ) := I.z^(3*omega a)
lemma spos : 0 < I.s := I.hh.trans_le I.hs
lemma tpos : 0 < I.t := I.spos.trans_le I.st
lemma err_pos (a) : 0 < I.err a := rpow_pos_of_pos I.pos.1 _
lemma err_eq (a) : I.err a = (h/l)^omega a := by
  rw [I.eqn,← rpow_mul I.pos.1.le]; rfl
lemma err_theta (ha : a ∈ Ioo (1:ℝ) 2) : I.z^θ a ≤ I.err a :=
  rpow_le_rpow_of_exponent_ge I.pos.1 I.pos.2 (omega_bounds ha).2.1
lemma err_linear (ha : a ∈ Ioo (1:ℝ) 2) : I.z ≤ I.err a := by
  simpa only [rpow_one,err] using rpow_le_rpow_of_exponent_ge I.pos.1 I.pos.2
    (omega_bounds ha).2.2.2.le
lemma err_small (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (he' : ε ≤ h) :
    (ε/I.s)^θ a ≤ I.err a := by
  have hs := I.spos
  refine le_trans ?_ (I.err_theta ha)
  rw [← I.left]
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right he' hs.le)
    (theta_range ha).1.le
lemma err_late (ha : a ∈ Ioo (1:ℝ) 2) : (h/I.t)^θ a ≤ I.err a := by
  apply le_trans _ (I.err_theta ha)
  rw [← I.left]
  exact rpow_le_rpow (div_pos I.hh I.tpos).le
    (div_le_div_of_nonneg_left I.hh.le I.spos I.st) (theta_range ha).1.le

end Window
end StableHeat.Mix
