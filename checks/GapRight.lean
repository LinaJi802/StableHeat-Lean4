import checks.GapLaw

/-! Weak continuity in the state with simultaneous motion of the profile.
Stopping the gap at t then gives right continuity on the unit interval. -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 


lemma dilation (S : Heat.Shape f) (hb : 0 < b) :
    ∃ B, ∀ r ≥ b, ∀ s ≥ b, ∀ y, |f (y/√s) - f (y/√r)| ≤ B * |s-r| := by
  obtain ⟨C,hc,h⟩ := S.bound
  refine ⟨C/(2*b),fun r hr s hs y => ?_⟩
  let d (v : ℝ) := -((y/√v)*S.D (y/√v))/(2*v)
  have hd (v) (hv : v ∈ Ici b) :
      HasDerivWithinAt (fun w => f (y/√w)) (d v) (Ici b) v := by
    have hp := hb.trans_le hv
    have hq := Real.sqrt_pos_of_pos hp
    have ht := ((hasDerivAt_const v y).div (Real.hasDerivAt_sqrt hp.ne') hq.ne')
    refine ((S.df _).comp v ht).hasDerivWithinAt.congr_deriv ?_
    dsimp only [d,Pi.div_apply]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  have he (v) (hv : v ∈ Ici b) : ‖d v‖ ≤ C/(2*b) := by
    have hp := hb.trans_le hv
    unfold d
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*v)]
    exact (div_le_div_of_nonneg_right (h _).2.2.2 (by positivity)).trans
      (div_le_div_of_nonneg_left hc (by positivity)
        (mul_le_mul_of_nonneg_left hv (by norm_num)))
  simpa only [Real.norm_eq_abs] using (convex_Ici b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (show r ∈ Ici b from hr) (show s ∈ Ici b from hs)

lemma dilation_lim {ι : Type*} {l : Filter ι} {U : ι → State} {v : ι → ℝ}
    (S : Heat.Shape f) (hu : Tendsto U l (𝓝 μ)) (hv : Tendsto v l (𝓝 r))
    (hr : 0 < r) (x) :
    Tendsto (fun i => eval (U i) (fun y => f ((y-x)/√(v i)))) l
      (𝓝 (eval μ (fun y => f ((y-x)/√r)))) := by
  obtain ⟨C,_,hc⟩ := S.bound
  let g (v y : ℝ) := f ((y-x)/√v)
  have hg (v) : Continuous (g v) := S.cf.comp ((continuous_id'.sub continuous_const).div_const _)
  have hi (v) : BB (g v) := ⟨(hg v).measurable,C,fun _ => (hc _).1⟩
  have ht := ((eval_continuous (hg r) (hi r).bound.choose_spec).tendsto μ).comp hu
  suffices H : Tendsto (fun i => eval (U i) (g (v i)) - eval (U i) (g r)) l (𝓝 0) by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using H.add ht
  obtain ⟨B,hB⟩ := dilation S (half_pos hr)
  have hb := (((hv.sub_const r).abs.const_mul B).mul ((mass_cont.tendsto _).comp hu))
  simp only [sub_self,abs_zero,mul_zero,zero_mul,Function.comp_def] at hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hv.eventually (lt_mem_nhds (half_lt_self hr))] with i hip
  rw [Real.norm_eq_abs,eval,eval,← integral_sub (hi _).integrable (hi _).integrable]
  exact bound_eval (U i) (φ := fun y => g (v i) y - g r y)
    (fun y => hB r (half_lt_self hr).le _ hip.le (y-x))

lemma moving_lim {ι : Type*} {l : Filter ι} {U : ι → State} {v : ι → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (hu : Tendsto U l (𝓝 μ)) (hv : Tendsto v l (𝓝 r))
    (hr : 0 < r) (x) :
    Tendsto (fun i => transform (infiniteTest a (v i) x) (U i)) l
      (𝓝 (transform (infiniteTest a r x) μ)) := by
  obtain ⟨S,_⟩ := (Shooting.canonical a ha).stationary (Shooting.canonical_even ha)
  unfold transform infiniteTest
  simp_rw [F_eq ha,eval_scale]
  exact ((hv.rpow_const (.inl hr.ne')).mul (dilation_lim S hu hv hr x)).neg.rexp

def stopG (X Y : Path Ω) (a z h t x s : ℝ) := G X Y a z h t x (min s t)

omit m in
lemma right_at {ω : Ω} (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : IsCadlag (fun s => X (max s 0) ω)) (hy : IsCadlag (fun s => Y (max s 0) ω))
    (ht : 0 ≤ t) (hh : 0 < h) (z x) :
    IsRightContinuous (fun s => stopG X Y a z h t x (max s 0) ω) := by
  intro s
  change Tendsto _ _ (𝓝 (G X Y a z h t x (min (max s 0) t) ω))
  by_cases hs : s < t
  · have he := max_le hs.le ht
    rw [min_eq_left he]
    have hm := ((continuous_id'.max (continuous_const (y := (0:ℝ)))).continuousWithinAt
      (x := s) (s := Ioi s)).tendsto
    have hr := hm.const_sub (t+h)
    have hp : 0 < t+h-max s 0 := by linarith
    refine (((moving_lim ha (hy.isRightContinuous s).tendsto hr hp x).sub
      (moving_lim ha (hx.isRightContinuous s).tendsto hr hp x)).div_const z).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr'
    rw [stopG,min_eq_left (max_le (le_of_lt hr') ht)]
    rfl
  · have he := le_of_not_gt hs
    rw [min_eq_right (he.trans (le_max_left _ _))]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [stopG,min_eq_right ((he.trans (le_of_lt hr)).trans (le_max_left _ _))]

omit [IsProbabilityMeasure P] in
lemma right (H : Twin N μ η X Y u u') (ht : 0 ≤ t) (hh : 0 < h) (z x) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun s => stopG X Y a z h t x (max s 0) ω) := by
  filter_upwards [H.high.cadlag,H.low.cadlag] with ω hx hy
  exact right_at H.ha hx hy ht hh z x

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.right

