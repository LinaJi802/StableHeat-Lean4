import StableHeat.Heat.SharpDecay
import StableHeat.Regularity.EntranceEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Dirac-source limit and the deficit estimate (eq:deficit)

No prior existence or regularity of a very singular limit is used.
-/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory Heat Shooting

namespace Profile
variable {a l t d : ℝ} (P : Profile a)

lemma scaled_decay (he : Function.Even P.F) (G : Ground P.W l) (hd : d < 1/2) :
    ∃ C > 0, ∀ L ≥ 1, ∀ x, P.F x - pointV a L 1 x ≤ C * L^(-q a l) * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := P.sharp_decay he G hd
  refine ⟨C,hC,fun L hL x => ?_⟩
  let t := L ^ (γ a)⁻¹
  have hg := gamma_pos P.range_a
  have ht : 1 ≤ t := one_le_rpow hL (inv_nonneg.mpr hg.le)
  have ht' := zero_lt_one.trans_le ht
  have e : t^γ a = L := rpow_inv_rpow (zero_le_one.trans hL) hg.ne'
  have ep : t^(-(l+1/2)) = t^(-p a)*L^(-q a l) := by
    rw [← e,← rpow_mul ht'.le,← rpow_add ht']
    congr 1
    have hq := gamma_q (l := l) P.range_a
    unfold ρ at hq
    linarith
  have hx := h t ht (x*√t)
  rw [P.gap_rescale ht',mul_div_cancel_right₀ _ (sqrt_pos_of_pos ht').ne',
    finiteProfile,e,ep] at hx
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos ht' (-p a))
  linarith

theorem deficit (he : Function.Even P.F) (G : Ground P.W l) (hd : d < 1/2) :
    ∃ C > 0, ∀ L > 0, ∀ x, 0 ≤ P.F x - pointV a L 1 x ∧
      P.F x - pointV a L 1 x ≤ C * L ^ (-q a l) * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := P.scaled_decay he G hd
  obtain ⟨B,hB,hb⟩ := P.above (max d (1/3)) (lt_max_of_lt_right (by norm_num))
    (max_lt hd (by norm_num))
  refine ⟨max C B,lt_max_of_lt_left hC,fun L hL x => ⟨sub_nonneg.mpr ?_,?_⟩⟩
  · simpa using P.dominates he hL.le zero_lt_one x
  · rcases le_total 1 L with ht|ht
    · apply (h L ht x).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hL.le _)) (exp_pos _).le
    · apply (sub_le_self _ ((point_mild P.range_a hL.le).nn _ zero_lt_one _)).trans
      apply (hb x).trans
      have hq := (P.rates G.toMode).2.2.1
      have hill := one_le_rpow_of_pos_of_le_one_of_nonpos hL ht (neg_nonpos.mpr hq.le)
      have hn := hB.le.trans (le_max_right C B)
      exact mul_le_mul ((le_max_right C B).trans (le_mul_of_one_le_right hn hill))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _))
          (sq_nonneg _))) (exp_pos _).le (mul_nonneg hn (rpow_nonneg hL.le _))

theorem point_limit (he : Function.Even P.F) (x) :
    Tendsto (fun L : ℝ => pointV a L 1 x) atTop (𝓝 (P.F x)) :=
  Entrance.point_limit P he x

end Profile

/-- The limit used in the paper, from the mild evolution of a finite point mass. -/
def F (a x : ℝ) : ℝ := limUnder atTop fun L : ℝ => pointV a L 1 x
def W (a x : ℝ) : ℝ := a * F a x ^ (a-1)
def Lambda (a : ℝ) : ℝ := Form.rayleigh (W a)

variable {a : ℝ}

theorem F_eq (ha : a ∈ Ioo (1:ℝ) 2) : F a = (canonical a ha).F :=
  funext fun x => ((canonical a ha).point_limit (canonical_even ha) x).limUnder_eq

theorem W_eq (ha : a ∈ Ioo (1:ℝ) 2) : W a = (canonical a ha).W := by
  ext x
  rw [W,F_eq ha]
  rfl

theorem Lambda_eq (ha : a ∈ Ioo (1:ℝ) 2) : Lambda a = Λ a := by
  rw [Lambda,Λ,W_eq ha,potential_eq ha]

theorem Lambda_continuous : ContinuousOn Lambda (Ioo (1:ℝ) 2) :=
  Λ_continuous.congr (fun _ ha => Lambda_eq ha)

theorem Lambda_strict : StrictAntiOn Lambda (Ioo (1:ℝ) 2) := by
  intro a ha b hb hab
  rw [Lambda_eq ha,Lambda_eq hb]
  exact Λ_strict ha hb hab

theorem Lambda_ground (ha : a ∈ Ioo (1:ℝ) 2) : Nonempty (Ground (W a) (Lambda a)) := by
  rw [W_eq ha,Lambda_eq ha,Λ_eq ha]
  exact ⟨eigen ha⟩

theorem Lambda_mode (ha : a ∈ Ioo (1:ℝ) 2) :
    Nonempty (Mode (canonical a ha).W (Lambda a)) := by
  rw [Lambda_eq ha]
  exact Λ_mode ha

theorem point_deficit (ha : a ∈ Ioo (1:ℝ) 2) {d : ℝ} (hd : d < 1/2) :
    ∃ C > 0, ∀ L > 0, ∀ x, 0 ≤ F a x - pointV a L 1 x ∧
      F a x - pointV a L 1 x ≤ C * L ^ (-q a (Lambda a)) * exp (-d*x^2) := by
  rw [F_eq ha,Lambda_eq ha,Λ_eq ha]
  exact (canonical a ha).deficit (canonical_even ha) (eigen ha) hd

end StableHeat
