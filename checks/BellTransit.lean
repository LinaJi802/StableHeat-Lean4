import checks.BellFlow

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


def bell_shape : Heat.Shape bell where
  D := deriv bell
  L := lap bell
  df x := (bell_smooth.diff x).hasDerivAt
  dd x := (bell_smooth.diff' x).hasDerivAt
  cl := bell_smooth.lap_cont
  bound := by
    obtain ⟨C,hC,hb⟩ := bell_smooth.bounded
    refine ⟨max C 2,le_max_of_le_left hC,fun x => ?_⟩
    have h := hb x
    refine ⟨h.1.trans (le_max_left _ _),h.2.1.trans (le_max_left _ _),
      h.2.2.trans (le_max_left _ _),?_⟩
    rw [bell_deriv,show x*(-(x/2)*bell x) = -(x^2*bell x)/2 by ring,
      abs_div,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg x) (bell_data.nn x)),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_max_of_le_right (by linarith [bell_moment x])

def slide (a t x : ℝ) (φ : ℝ → ℝ) (s : ℝ) := zoom a (t-s) x φ
def slideOp (a t x : ℝ) (φ : ℝ → ℝ) (s : ℝ) := transported a (t-s) x φ

theorem bell_transit (ha : 1 < a) (ht : T < t) (x : ℝ) :
    Transit T (slide a t x bell) (slideOp a t x bell) := by
  refine ⟨?_,?_,⟨_,_,bell_flow ha (sub_pos.mpr ht) x,?_⟩,?_⟩
  · unfold Function.uncurry slide zoom coord bell
    fun_prop
  · have hc := (bell_op_data a).1.measurable
    unfold Function.uncurry slideOp transported zoom coord
    fun_prop
  · intro s hs
    simp only [slide,slideOp,forward,forwardOp,max_eq_left (sub_nonneg.mpr hs.2),
      show t-T+(T-s) = t-s by ring,and_self]
  intro s hs l hl U μ hu
  have hr : 0 < t-s := sub_pos.mpr (hs.2.trans_lt ht)
  have h₁ : Tendsto (fun r => t-r) l (𝓝 (t-s)) :=
    (tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)).const_sub _
  have hv := Laplace.dilation_lim bell_shape hu h₁ hr x
  unfold transform slide zoom coord
  simp_rw [eval_scale]
  exact ((h₁.rpow_const (.inl hr.ne')).mul hv).neg.rexp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bell_transit

