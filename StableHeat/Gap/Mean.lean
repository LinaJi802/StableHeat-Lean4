import StableHeat.Gap.Interior

/-! Short-time expansion of a heat segment using the source only. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


lemma mean_limit {G : ℝ → ℝ → ℝ} (hr : r < T)
    (hi : ∀ t ∈ Ioc r T, IntervalIntegrable (G t) volume r t)
    (hc : Tendsto (Function.uncurry G) (𝓝[{p : ℝ × ℝ | p.2 ∈ Icc r p.1 ∧ p.1 ≤ T}] (r,r))
      (𝓝 b)) :
    Tendsto (fun t => (∫ z in r..t, G t z) / (t-r)) (𝓝[>] r) (𝓝 b) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc (ε/2) (by positivity)
  refine ⟨min δ (T-r),lt_min hδ (sub_pos.mpr hr),?_⟩
  intro t ht ht'
  have ht : r < t := ht
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht),lt_min_iff] at ht'
  have htT : t ≤ T := by linarith [ht'.2]
  have he : |(∫ z in r..t, G t z) - b * (t-r)| ≤ ε/2 * (t-r) := by
    have hk := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := r) (b := t) (f := fun z => G t z - b) (C := ε/2) (by
        rw [uIoc_of_le ht.le]
        intro z hz
        have he := h (x := (t,z)) ⟨Ioc_subset_Icc_self hz,htT⟩ (by
          rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht),
            abs_of_pos (sub_pos.mpr hz.1)]
          exact max_lt ht'.1 (by linarith [hz.2,ht'.1]))
        rw [Real.dist_eq] at he
        rw [Real.norm_eq_abs]; exact he.le)
    rw [intervalIntegral.integral_sub (hi t ⟨ht,htT⟩) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,mul_comm _ b,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht)] at hk
    exact hk
  rw [Real.dist_eq,div_sub' (sub_pos.mpr ht).ne',mul_comm (t-r) b,abs_div,abs_of_pos (sub_pos.mpr ht),
    div_lt_iff₀ (sub_pos.mpr ht)]
  exact he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (sub_pos.mpr ht))

lemma avg_source (H : Segment s T u F)
    (h : ∀ z ∈ Icc s T, ∀ x, |F z x| ≤ C)
    (hs : s ≤ r) (hr : r < T) (x : ℝ)
    (hc : ∀ {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {τ Y : ι → ℝ},
      Tendsto τ L (𝓝 r) → (∀ᶠ i in L, τ i ∈ Icc s T) → Tendsto Y L (𝓝 (√r*x)) →
        Tendsto (fun i => F (τ i) (Y i)) L (𝓝 (F r (√r*x)))) :
    Tendsto (fun t => (u t (√t*x) - P (t-r) (u r) (√t*x))/(t-r))
      (𝓝[>] r) (𝓝 (F r (√r*x))) := by
  let G (t z) := back F t (√t*x) z
  apply Tendsto.congr' (f₁ := fun t => (∫ z in r..t, G t z)/(t-r))
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds hr)] with t h₁ h₂
    rw [(increment H hs (mem_Ioi.mp h₁).le h₂ (√t*x)).2]
  refine mean_limit hr (fun t ht => (increment H hs ht.1.le ht.2 _).1) ?_
  let L := 𝓝[{p : ℝ × ℝ | p.2 ∈ Icc r p.1 ∧ p.1 ≤ T}] (r,r)
  have ht : Tendsto Prod.fst L (𝓝 r) := continuous_fst.continuousWithinAt
  have hz : Tendsto Prod.snd L (𝓝 r) := continuous_snd.continuousWithinAt
  have he : ∀ᶠ p in L, p.2 ∈ Icc s T := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨hs.trans hp.1.1,hp.1.2.trans hp.2⟩
  conv_rhs => rw [show F r (√r*x) = ∫ _ : ℝ, F r (√r*x) ∂m by simp]
  refine tendsto_integral_filter_of_dominated_convergence (μ := m)
    (F := fun p : ℝ × ℝ => fun y => F p.2 (√p.1*x + √(p.1-p.2)*y))
    (fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [he] with p hp
    exact ((H.source _ hp).integral _ _).aestronglyMeasurable
  · filter_upwards [he] with p hp
    filter_upwards with y
    rw [Real.norm_eq_abs]; exact h _ hp _
  · filter_upwards with y
    apply hc hz he
    simpa only [sub_self,Real.sqrt_zero,zero_mul,add_zero] using
      (ht.sqrt.mul_const x).add ((ht.sub hz).sqrt.mul_const y)

end StableHeat.Gap

