import StableHeat.Stability.Test

/-! Pointwise L¹ stability for every common differentiation point of a sequence of initial states. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {m : ℕ → State} {b : ℕ → ℝ} {ε : ℝ}

lemma spread_cont (a t r) : Continuous (fun μ => spread a μ t r) := by
  have he (μ : State) : (μ : Measure ℝ).real univ = mass μ := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,mass]
  simp_rw [spread,ceiling,he]
  have := mass_cont
  fun_prop

lemma density_triangle (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hs : 0 ≤ s) (hst : s < t)
    (hx : DensityPoint (base a) (state a d μ) (density a d μ) t x)
    (hy : DensityPoint (base a) (state a d ν) (density a d ν) t x) (he : 0 < ε) :
    (∫ ω, |density a d ν t ω x - density a d μ t ω x| ∂base a) ≤
      allowance ε (spread a μ t (t-s)) + allowance ε (spread a ν t (t-s)) +
      ∫ ω, |M (t-s) x (state a d ν s ω) - M (t-s) x (state a d μ s ω)| ∂base a := by
  have hi := (density_error ha hd μ hs hst hx he).add (density_error ha hd ν hs hst hy he)
  have hg := (heatTest_data (sub_pos.mpr hst) x).toBB
  have hj : Integrable (fun ω => |M (t-s) x (state a d ν s ω) - M (t-s) x (state a d μ s ω)|)
      (base a) := ((eval_int ha hd _ hs hg).sub (eval_int ha hd _ hs hg)).abs
  refine le_trans ?_ (add_le_add hi.le le_rfl)
  rw [← integral_add hi.int hj]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.int.add hj) ?_
  filter_upwards with ω
  generalize density a d ν t ω x = u
  generalize density a d μ t ω x = v
  generalize M (t-s) x (state a d ν s ω) = p
  generalize M (t-s) x (state a d μ s ω) = q
  linarith only [abs_sub_le u p v,abs_sub_le p q v,abs_sub_comm v q]

lemma density_stability (ha : a ∈ Ioo (1:ℝ) 2) (hb : ∀ n, 0 < b n)
    (hm : Tendsto m atTop (𝓝 μ)) (ht : 0 < t) :
    ∀ᵐ x, Tendsto (fun n => ∫ ω, |density a (b n) (m n) t ω x -
      density a (b n) μ t ω x| ∂base a) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr (fun n => density_point ha (hb n) μ ht),
    ae_all_iff.mpr (fun n => density_point ha (hb n) (m n) ht)] with x hx hy
  refine tendsto_order.mpr ⟨fun r hr => .of_forall fun _ =>
    hr.trans_le (integral_nonneg fun _ => abs_nonneg _),fun r hr => ?_⟩
  have hv := (spread_zero ha μ t).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨h,hh,hl,hu⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ht)).and
      (Joint.allowance_small hv (show 0 < r/4 by positivity)))).exists
  have hs := sub_pos.mpr hl
  have hs' := sub_lt_self t (show 0 < h from hh)
  rw [← sub_sub_cancel t h] at hu
  have he := eval_stability ha hb hm hs (heatTest_data (sub_pos.mpr hs') x).toBB
  have hc : Continuous (allowance (r/4/8)) := by unfold allowance; fun_prop
  have hn := ((hc.comp (spread_cont a t (t-(t-h)))).tendsto _).comp hm
  have hv' := (hn.const_add (allowance (r/4/8) (spread a μ t (t-(t-h))))).add he
  filter_upwards [hv'.eventually (gt_mem_nhds (show _ < r by
    dsimp only [Function.comp_apply]; linarith only [hu,hr]))] with n hn'
  exact (density_triangle ha (hb n) hs.le hs' (hx n) (hy n)
    (show 0 < r/4/8 by positivity)).trans_lt hn'

end StableHeat.Cut
