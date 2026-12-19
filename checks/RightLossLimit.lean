import checks.FullJumpSum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Geometric
variable {x y u v ε : ℝ}
variable {B k d L A C z w : ℝ}

def activeD (x y u v ε : ℝ) :=
  if 0 < x*y then ENNReal.ofReal (jumpD x y u v ε) else 0

lemma activeD_limit (x y u v : ℝ) :
    Tendsto (activeD x y u v) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (jumpD x y u v 0))) := by
  have h : Tendsto (fun e : ℝ => (x+e)*(y+e)) (𝓝[>] 0) (𝓝 ((x+0)*(y+0))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_add x).mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_add y)
  by_cases he : 0 < x*y
  · have hx : x+0 ≠ 0 := by simpa using left_ne_zero_of_mul he.ne'
    have hy : y+0 ≠ 0 := by simpa using right_ne_zero_of_mul he.ne'
    have h₀ := tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    have hh := ((h.sqrt.const_mul (1/2:ℝ)).mul
      (((((h₀.const_add u).div (h₀.const_add x) hx).sqrt).sub
        (((h₀.const_add v).div (h₀.const_add y) hy).sqrt)).pow 2))
    have hp : 0 < (x+0)*(y+0) := by simpa using he
    rw [jumpD,ite_eq_left hp]
    apply ((ENNReal.continuous_ofReal.tendsto _).comp hh).congr'
    filter_upwards [h.eventually (lt_mem_nhds hp)] with e h₁
    simp only [Function.comp_apply,activeD,ite_eq_left he,jumpD,ite_eq_left h₁]
    rfl
  unfold activeD
  simp only [ite_eq_right he,show jumpD x y u v 0 = 0 by simp [jumpD,he],
    ENNReal.ofReal_zero]
  exact tendsto_const_nhds

lemma sum_jump_limit {ι : Type*} (X Y U V : ι → ℝ) :
    (∑' i, ENNReal.ofReal (jumpD (X i) (Y i) (U i) (V i) 0)) ≤
      liminf (fun e => ∑' i, ENNReal.ofReal (jumpD (X i) (Y i) (U i) (V i) (max e 0)))
        (𝓝[>] 0) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have h := tendsto_finsetSum (f := fun i e => activeD (X i) (Y i) (U i) (V i) e)
    (a := fun i => ENNReal.ofReal (jumpD (X i) (Y i) (U i) (V i) 0)) S
    (fun _ _ => activeD_limit _ _ _ _)
  refine h.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [max_eq_left (show 0 ≤ e from le_of_lt he)]
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_tsum S)
  intro i _
  unfold activeD
  split <;> simp

end Details

end Manuscript

#print axioms Manuscript.Details.activeD_limit
#print axioms Manuscript.Details.sum_jump_limit

