import StableHeat.Stability.Credit

/-! Uniform continuity for bounded test observations at positive deterministic times. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {G : ℝ → ℝ} {C ε : ℝ} {m : ℕ → State} {b : ℕ → ℝ}

lemma test_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hG : BB G) (hC : 0 < C) (hB : ∀ x, |G x| ≤ C) (μ ν) (hs : 0 < s) (hst : s ≤ t)
    (he : 0 < ε) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) (hl : ∀ x, f x ≤ 1) :
    heatOverlap f s μ ν -
      (∫ x, f x)*(allowance ε (spread a μ s s)+allowance ε (spread a ν s s)) ≤
      ∫ ω, credit a d G C μ ν t ω ∂base a := by
  have hm := hi.mul_bdd ((Joint.M_space hs μ).min
      (Joint.M_space hs ν)).aestronglyMeasurable (ae_of_all _ (min_M_bound hs μ ν))
  refine le_trans ?_ (credit_lower ha hd hG hC hB μ ν hs hst)
  rw [heatOverlap,← integral_mul_const,← integral_sub hm (hi.mul_const _)]
  refine integral_mono_ae (hm.sub (hi.mul_const _)) (overlap_int ha hd μ ν hs).integral_prod_right ?_
  filter_upwards [common_point ha hd μ ν hs he] with x hx
  rw [← mul_sub]
  refine le_trans (mul_le_mul_of_nonneg_left hx (hn x)) (mul_le_of_le_one_left ?_ (hl _))
  exact integral_nonneg fun ω => le_min (density_nn _ _ _ _ _ _) (density_nn _ _ _ _ _ _)

lemma credit_eventually (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ n, 0 < b n)
    (hG : BB G) (hC : 0 < C) (hB : ∀ x, |G x| ≤ C) (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 < t) (hr : r < mass μ) :
    ∀ᶠ n in atTop, r < ∫ ω, credit a (b n) G C μ (m n) t ω ∂base a := by
  obtain ⟨f,hf,hc,hi,hn,hl,hu⟩ := weight_large μ hr
  let B := ∫ x, f x
  have hh : Tendsto (fun ε : ℝ => eval μ f - B*(4*ε+4*ε)) (𝓝[>] 0) (𝓝 (eval μ f)) := by
    simpa using ((show Continuous (fun ε : ℝ => eval μ f - B*(4*ε+4*ε)) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε,he,her⟩ := (eventually_mem_nhdsWithin.and (hh.eventually (lt_mem_nhds hu))).exists
  have hi' : Continuous (allowance ε) := by unfold allowance; fun_prop
  have hlim := (hi'.tendsto _).comp (initial_spread ha μ)
  have h₁ := (heat_at_zero μ hf hc).sub ((hlim.add hlim).const_mul B)
  have heq : allowance ε 0 = 4*ε := by simp [allowance]
  rw [heq] at h₁
  obtain ⟨s,hs,hst,hsr⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds ht)).and
      (h₁.eventually (lt_mem_nhds her)))).exists
  have h₂ := (heatOverlap_lim hm hs hf hi hn).sub (((hi'.comp (spread_state a s)).tendsto μ |>.comp hm
    |>.const_add (allowance ε (spread a μ s s))).const_mul B)
  filter_upwards [h₂.eventually (lt_mem_nhds hsr)] with n hn'
  exact hn'.trans_le (test_lower ha (hb n) hG hC hB _ _ hs hst he hi hn hl)

lemma credit_eval (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (ht : 0 ≤ t) (hG : BB G) (C) :
    (∫ ω, credit a d G C μ ν t ω ∂base a) =
      (mass μ + mass ν - (∫ ω, |eval (state a d ν t ω) G - eval (state a d μ t ω) G| ∂base a)/C)/2 := by
  have hi := (mass_moment ha hd μ ht).int
  have hj := (mass_moment ha hd ν ht).int
  have hk := eval_int ha hd ν ht hG
  have hl := eval_int ha hd μ ht hG
  simp only [credit]
  rw [integral_div,integral_sub (f := fun w => mass (state a d μ t w)+mass (state a d ν t w))
    (g := fun w => |eval (state a d ν t w) G - eval (state a d μ t w) G|/C)
    (hi.add hj) ((hk.sub hl).abs.div_const _),integral_div,integral_add hi hj,
    mass_mean ha hd _ ht,mass_mean ha hd _ ht]

lemma eval_stability (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ n, 0 < b n)
    (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 < t) (hG : BB G) :
    Tendsto (fun n => ∫ ω, |eval (state a (b n) (m n) t ω) G -
      eval (state a (b n) μ t ω) G| ∂base a) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hG.bound
  let C := |D|+1
  have hC : 0 < C := by unfold C; positivity
  have hB x : |G x| ≤ C := (hD x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine tendsto_order.mpr ⟨fun r hr => .of_forall fun _ =>
    hr.trans_le (integral_nonneg fun _ => abs_nonneg _),fun r hr => ?_⟩
  have hp := div_pos hr hC
  filter_upwards [credit_eventually ha hb hG hC hB hm ht (r := mass μ - (r/C)/4) (by linarith),
    ((mass_cont.tendsto _).comp hm).eventually
      (gt_mem_nhds (show mass μ < mass μ + (r/C)/2 by linarith))] with n hn hh
  rw [credit_eval ha (hb n) _ _ ht.le hG] at hn
  dsimp only [Function.comp_apply] at hh
  apply (div_lt_div_iff_of_pos_right hC).mp
  linarith only [hn,hh]

end StableHeat.Cut
