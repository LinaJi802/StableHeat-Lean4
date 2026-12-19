import StableHeat.Gap.Scale

/-! Joint interior continuity for transported heat segments with bounded source. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


lemma increment (H : Segment s T u F) (hs : s ≤ r) (hr : r ≤ t) (ht : t ≤ T) (x) :
    IntervalIntegrable (back F t x) volume r t ∧
    u t x - P (t-r) (u r) x = ∫ z in r..t, back F t x z := by
  have hi := H.ac hs hr ht x
  have hd := H.diff hs hr ht x
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr]
    have he := hi.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr] at he
    exact he.congr (hd.mono fun _ hx => hx.deriv)
  · have he : (∫ z in r..t, deriv (back u t x) z) = ∫ z in r..t, back F t x z := by
      rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hd.mono fun _ hx => hx.deriv)
    rw [← he,hi.integral_deriv_eq_sub,back,sub_self,P_zero]; rfl

lemma increment_bound (H : Segment s T u F)
    (h : ∀ z ∈ Icc s T, ∀ x, |F z x| ≤ C)
    (hs : s ≤ r) (hr : r ≤ t) (ht : t ≤ T) (x) :
    |u t x - P (t-r) (u r) x| ≤ C * |t-r| := by
  rw [(increment H hs hr ht x).2,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hr]
  intro z hz
  rw [Real.norm_eq_abs]
  exact P_bound (h z ⟨hs.trans hz.1.le,hz.2.trans ht⟩) _ _

variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {τ Y : ι → ℝ}

lemma heat_limit (hf : BB f) (hi : Integrable f)
    (hr : 0 < r) (ht : Tendsto τ L (𝓝 r)) (hy : Tendsto Y L (𝓝 y)) :
    Tendsto (fun i => P (τ i) f (Y i)) L (𝓝 (P r f y)) := by
  have hp := ht.eventually (le_mem_nhds (half_lt_self hr))
  have hh := half_pos hr
  have hz := Z_pos
  rw [P_density hf.meas hr]
  apply Tendsto.congr' (f₁ := fun i => ∫ z, K (τ i) (z-Y i)*f z)
    (hp.mono fun i he => (P_density hf.meas (hh.trans_le he) (Y i)).symm)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => Z/√(r/2)*‖f z‖)
    (.of_forall fun i => by unfold K; fun_prop) ?_ (hi.norm.const_mul _) ?_
  · filter_upwards [hp] with i he
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (K_pos (hh.trans_le he) _)]
    exact mul_le_mul_of_nonneg_right ((K_bound (hh.trans_le he) _).trans
      (div_le_div_of_nonneg_left hz.le (sqrt_pos_of_pos hh) (sqrt_le_sqrt he))) (norm_nonneg _)
  · filter_upwards with z
    unfold K
    exact ((tendsto_const_nhds.div ht.sqrt (sqrt_pos_of_pos hr).ne').mul
      (((((hy.const_sub z).pow 2).neg).div (ht.const_mul 2) (by positivity)).rexp)).mul_const _

theorem joint (H : Segment s T u F)
    (h : ∀ z ∈ Icc s T, ∀ x, |F z x| ≤ C)
    (hi : ∀ z ∈ Icc s T, Integrable (u z))
    (hr : r ∈ Ioc s T) (ht : Tendsto τ L (𝓝 r))
    (h' : ∀ᶠ i in L, τ i ∈ Icc s T) (hy : Tendsto Y L (𝓝 y)) :
    Tendsto (fun i => u (τ i) (Y i)) L (𝓝 (u r y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : Tendsto (fun b => C * |r-b|) (𝓝[<] r) (𝓝 0) := by
    have e : Tendsto (fun z : ℝ => z) (𝓝[<] r) (𝓝 r) := nhdsWithin_le_nhds
    simpa using (e.const_sub r).abs.const_mul C
  obtain ⟨b,hb,hs,he⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr.1)).and
      (h₁.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))))).exists
  have hbr : b < r := hb
  have hb' : b ∈ Icc s T := ⟨(show s < b from hs).le,hbr.le.trans hr.2⟩
  have hc := heat_limit (H.bb b hb') (hi b hb') (sub_pos.mpr hbr) (ht.sub_const b) hy
  have hm := ((ht.sub_const b).abs.const_mul C).eventually (gt_mem_nhds he)
  filter_upwards [h',hm,ht.eventually (lt_mem_nhds hbr),
    Metric.tendsto_nhds.mp hc (ε/3) (by positivity)] with i hτ h₂ h₃ h₄
  rw [Real.dist_eq] at h₄ ⊢
  have hu := increment_bound H h hb'.1 (show b < τ i from h₃).le hτ.2 (Y i)
  have hv := increment_bound H h hb'.1 hbr.le hr.2 y
  exact (abs_sub_le _ (P (τ i-b) (u b) (Y i)) _).trans_lt (by
    have hz := abs_sub_le (P (τ i-b) (u b) (Y i)) (P (r-b) (u b) y) (u r y)
    rw [abs_sub_comm (P (r-b) (u b) y)] at hz
    linarith only [hu,hv,he,h₂,h₄,hz])

end StableHeat.Gap

