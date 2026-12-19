import StableHeat.Stability.Limits

/-! Weak convergence of starting states implies uniform L¹ continuity of total mass for the common-noise cutoff coupling. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {m : ℕ → State} {b : ℕ → ℝ}

lemma blend_eventually (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ n, 0 < b n)
    (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 < t) (hr : r < mass μ) :
    ∀ᶠ n in atTop, r < ∫ ω, blend a (b n) μ (m n) t ω ∂base a := by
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
  exact hn'.trans_le (common_lower ha (hb n) _ _ hs hst he hi hn hl)

lemma gap_identity (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (ht : 0 ≤ t) :
    (∫ w, |mass (state a d ν t w)-mass (state a d μ t w)| ∂base a) =
      mass μ + mass ν - 2*(∫ w, blend a d μ ν t w ∂base a) := by
  have hi := (mass_moment ha hd μ ht).int
  have hj := (mass_moment ha hd ν ht).int
  rw [← mass_mean ha hd μ ht,← mass_mean ha hd ν ht,← integral_add' hi hj,← integral_const_mul,
    ← integral_sub (hi.add hj) ((blend_int ha hd μ ν ht).const_mul _)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [Pi.add_apply,blend]
  rcases le_total (mass (state a d μ t w)) (mass (state a d ν t w)) with hh | hh
  · rw [min_eq_left hh,abs_of_nonneg (sub_nonneg.mpr hh)]; ring
  · rw [min_eq_right hh,abs_of_nonpos (sub_nonpos.mpr hh)]; ring

theorem mass_stability (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ n, 0 < b n)
    (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ w, |mass (state a (b n) (m n) t w) -
      mass (state a (b n) μ t w)| ∂base a) atTop (𝓝 0) := by
  have hu := (mass_cont.tendsto _).comp hm
  rcases ht.eq_or_lt with rfl|ht
  · simpa [state_zero,Function.comp_def] using (hu.sub_const (mass μ)).abs
  refine tendsto_order.mpr ⟨fun r hr => .of_forall fun _ =>
    hr.trans_le (integral_nonneg fun _ => abs_nonneg _),fun r hr => ?_⟩
  filter_upwards [blend_eventually ha hb hm ht (r := mass μ - r/4) (by linarith),
    hu.eventually (gt_mem_nhds (show mass μ < mass μ + r/2 by linarith))] with n hn hh
  rw [gap_identity ha (hb n) _ _ ht.le]
  dsimp only [Function.comp_apply] at hh
  linarith

end StableHeat.Cut
