import StableHeat.Gap.Picone

/-! Sharp Dirichlet form inequality at the symmetry point. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


variable (P : Profile a)

lemma bias_int (he : Function.Even P.F) (hf : MemLp f 2 m) : Integrable (bias P f) := by
  have h := (excess_int (profile_bounded P he) (p a) hf (v := 0) MemLp.zero).neg
  apply h.congr
  filter_upwards with x
  simp only [Pi.neg_apply,Pi.zero_apply,excess,bias,integrand]
  ring

lemma diff_le (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) : ‖diff P f ε x‖ ≤ ‖bias P f x‖ := by
  rw [diff,norm_mul,Real.norm_eq_abs (ε/_), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (abs_nonneg _)))

lemma diff_int (he : Function.Even P.F) (hf : MemLp f 2 m) (hε : 0 < ε) :
    Integrable (diff P f ε) := by
  have h := bias_int P he hf
  exact h.norm.mono' (h.aestronglyMeasurable.mul
    (measurable_const.div ((oddG_cont P).abs.measurable.add_const ε)).aestronglyMeasurable)
    (.of_forall (diff_le P hε f))

lemma diff_limit (he : Function.Even P.F) (G : Mode P.W l)
    (hf : MemLp f 2 m) (h₀ : f 0 = 0) :
    Tendsto (fun ε => ∫ x, diff P f ε x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖bias P f x‖)
    ?_ ?_ (bias_int P he hf).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (diff_int P he hf hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact .of_forall (diff_le P hε f)
  filter_upwards with x
  by_cases hx : x = 0
  · simp [hx,diff,bias,h₀]
  have hp : P.oddG x ≠ 0 := by
    rcases lt_or_gt_of_ne hx with h|h
    · have hn := oddG_pos P he G (neg_pos.mpr h)
      rw [oddG_odd P he x,neg_pos] at hn
      exact hn.ne
    · exact (oddG_pos P he G h).ne'
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [diff,add_zero,zero_div,mul_zero,Pi.div_apply] using
    (ht.div (tendsto_const_nhds (x := |P.oddG x|) |>.add ht)
      (by simpa using hp)).const_mul (bias P f x)

theorem dirichlet (he : Function.Even P.F) (G : Mode P.W l)
    (hf : MemLp f 2 m) (hv : MemLp v 2 m) (ha : LocalAC f) (h₀ : f 0 = 0)
    (hd : ∀ᵐ x, HasDerivAt f (v x) x) :
    p a * normSq f ≤ cost P.W f v := by
  have hV := profile_bounded P he
  have hi := excess_int hV (p a) hf hv
  rw [← sub_nonneg,← excess_eq hV (p a) hf hv]
  apply mul_nonneg Z_pos.le
  suffices 0 ≤ (∫ x, excess P.W (p a) f v x) + 0 by simpa using this
  apply ge_of_tendsto ((diff_limit P he G hf h₀).const_add _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi' := diff_int P he hf hε
  simpa only [integral_add' hi hi'] using picone_full P he ha h₀ hd hε (hi.add hi')

end StableHeat.Gap

