import StableHeat.Transfer.Grid

/-! Weak continuity of a finite prefix of the Gaussian screening ledger, with the location allowed to vary. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


lemma moving_obs {ι : Type*} {l : Filter ι} {u : ι → State} {v : ι → ℝ}
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 x))
    (hf : Data f) (hc : UniformContinuous f) :
    Tendsto (fun n => Mix.obs (u n) (v n) f) l (𝓝 (Mix.obs μ x f)) := by
  have hh (y) := Mix.center_data hf y
  have hs : Continuous (Mix.center x f) := hc.continuous.comp (continuous_id'.sub continuous_const)
  have h₁ := (eval_continuous hs (hh x).bound.choose_spec).tendsto μ |>.comp hu
  suffices H : Tendsto (fun n => Mix.obs (u n) (v n) f - Mix.obs (u n) x f) l (𝓝 0) by
    simpa only [Mix.obs,Function.comp_def,sub_add_cancel,zero_add] using H.add h₁
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let B := mass μ + 1
  have hb : 0 < B := by unfold B; linarith [mass_nn μ]
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hc (ε/B) (div_pos he hb)
  filter_upwards [((mass_cont.tendsto _).comp hu).eventually
    (gt_mem_nhds (show mass μ < B by unfold B; linarith)),Metric.tendsto_nhds.mp hv δ hδ]
    with n hn hn'
  have hi (y) := (hh y).toBB.integrable (μ := (u n : Measure ℝ))
  rw [Real.dist_eq,sub_zero,Mix.obs,Mix.obs,eval,eval,← integral_sub (hi _) (hi _)]
  refine abs_integral_le_integral_abs.trans_lt ?_
  refine lt_of_le_of_lt (integral_mono ((hi _).sub (hi _)).abs (integrable_const (ε/B)) ?_) ?_
  · intro y
    have ha := h (a := y - v n) (b := y - x) (by rw [dist_sub_left]; exact hn')
    rw [Real.dist_eq] at ha
    exact ha.le
  · change eval (u n) (fun _ => ε/B) < ε
    rw [eval_const]
    exact (mul_lt_mul_of_pos_left hn (div_pos he hb)).trans_eq (div_mul_cancel₀ ε hb.ne')

lemma gaussian_uc (hh : 0 < h) :
    UniformContinuous (fun y : ℝ => exp (-(1/64)*(y/√h)^2)) := by
  have ht : Tendsto (fun y : ℝ => y^2) (cocompact ℝ) atTop := by
    simpa [Function.comp_def,Real.norm_eq_abs] using
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E := ℝ))
  have hu := ht.const_mul_atTop_of_neg (by have := sqrt_pos_of_pos hh; exact
    (div_neg_of_neg_of_pos (by norm_num : -(1/64:ℝ) < 0) (by positivity : 0 < (√h)^2)))
  have he := tendsto_exp_atBot.comp hu
  refine Continuous.uniformContinuous_of_tendsto_cocompact (by fun_prop) (x := 0) ?_
  exact he.congr' (.of_forall fun y => by dsimp only [Function.comp_apply]; congr 1; ring)

lemma ledger_lim {ι : Type*} {l : Filter ι} {u : ι → State} {v : ι → ℝ}
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 x))
    (a) (hL : 0 ≤ L) (j : ℕ) :
    Tendsto (fun n => Mix.ledger a L (v n) j (u n)) l (𝓝 (Mix.ledger a L x j μ)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg := (Mix.grid_local a hL le_rfl (i+1)).hg
  have hc := ((gaussian_uc (grid_pos (i+1))).const_smul L).const_smul
    (grid (i+1)^(-StableHeat.p a))
  exact ((Real.continuous_exp.tendsto _).comp (moving_obs hu hv hg hc).neg).const_sub 1

end StableHeat.Cut
