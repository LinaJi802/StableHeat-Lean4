import StableHeat.Atoms.Martingale
import StableHeat.Paper.Equation

/-! Remove the stopping times using the local definition of the integral.
The drift is continuous and does not enter the jump formula. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t d : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {f : ℝ → ℝ} {I : ℝ → Ω → ℝ} {w : Ω} {p : Mark} [IsProbabilityMeasure P]

def atMark (a : ℝ) (u : Density Ω) (f : ℝ → ℝ) (w : Ω) (p : Mark) :=
  f p.2.1 * u p.1 w p.2.1 ^ (1/a) * p.2.2

theorem HasValues.jumps (hi : HasValues N u f I) (h : Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) :
    ∀ᵐ w ∂P, ∀ t > 0, ∀ d, Across (fun r => I r w) t d →
      d = ∫ p in Cloud.level t, atMark a u f w p ∂N.N w := by
  let _ := N.complete
  obtain ⟨τ,hτ⟩ := h.localization
  have hj (n : ℕ) : ∀ᵐ w ∂P, ∀ t ∈ Ioo 0 (τ n w), ∀ d,
      Across (fun r => I r w) t d →
      d = ∫ p in Cloud.level t, integrand a u f (τ n) 0 n w p ∂N.N w := by
    obtain ⟨Y,hy,hY,_⟩ := h.stopped_value N ha hf hτ n le_rfl (Nat.cast_nonneg n)
    have hk := stopped_known 0 n a h.predictable hf.meas (hτ.stopping n)
    have hy' := hy.signed (b := False) le_rfl (Nat.cast_nonneg n) hk
      (h.stopped_integrable ha le_rfl n hf hτ n)
      (stopped_time _ _ _ _ _ _) (fun e => e.elim)
    exact hy'.local_jump hk (Nat.cast_nonneg n) (fun w => (hτ.bounds n w).2)
      (fun _ hr => hi.compare h ha hf hτ n hy hY hr.1 hr.2)
  filter_upwards [hτ.exhaust,ae_all_iff.mpr hj] with w hw he t ht d hd
  obtain ⟨n,hn⟩ := (hw.eventually (eventually_gt_atTop t)).exists
  rw [he n t ⟨ht,hn⟩ d hd]
  refine setIntegral_congr_fun (Cloud.mlevel _) (fun p hp => ?_)
  have hp' : p.1 = t := hp
  simp only [integrand,min_eq_left (hτ.bounds n w).1,min_eq_right (hτ.bounds n w).2,
    atMark,hp',ite_eq_left (show t ∈ Ioc (0:ℝ) (τ n w) from ⟨ht,hn.le⟩)]

def prior (X : Path Ω) (w : Ω) (t : ℝ) : State :=
  leftLim (fun r => X (max r 0) w) t

omit m [IsProbabilityMeasure P] in
lemma across_output (hc : IsCadlag (fun r => X (max r 0) w))
    (hf : Test f) (ht : 0 < t) :
    Across (fun r => output X f 0 r w) t
      (SPDE.eval (X t w) f - SPDE.eval (prior X w t) f) := by
  let Y := fun r => X (max r 0) w
  let D := fun r => drift X f w 0 (max r 0)
  let Z := fun r => SPDE.eval (Y r) f - SPDE.eval (X 0 w) f - D r
  have hD : Continuous D := drift_continuous hc hf
  have hz : Across Z t (SPDE.eval (X t w) f - SPDE.eval (prior X w t) f) := by
    have hl : Tendsto Y (Joint.left t) (𝓝 (prior X w t)) :=
      (hc.tendsto_nhdsLT_leftLim t).mono_left (nhdsWithin_mono _ inter_subset_right)
    have hr : Tendsto Y (Joint.right t) (𝓝 (X t w)) := by
      have hh : Tendsto Y (Joint.right t) (𝓝 (Y t)) :=
        (hc.isRightContinuous t).tendsto.mono_left (nhdsWithin_mono _ inter_subset_right)
      simpa only [Y,max_eq_left ht.le] using hh
    refine ⟨_,_,(((hf.eval_cont.tendsto _).comp hl).sub_const _).sub
      ((hD.tendsto t).mono_left nhdsWithin_le_nhds),
      (((hf.eval_cont.tendsto _).comp hr).sub_const _).sub
      ((hD.tendsto t).mono_left nhdsWithin_le_nhds),?_⟩
    ring
  have he (S : Set ℝ) : Z =ᶠ[𝓝[S] t] fun r => output X f 0 r w := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr
    simp only [Z,Y,D,output,max_eq_left (show 0 ≤ r from hr)]
  exact hz.congr (he _) (he _)

theorem WeakSolution.jumps (h : WeakSolution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Test f) :
    ∀ᵐ w ∂P, ∀ t > 0, SPDE.eval (X t w) f - SPDE.eval (prior X w t) f =
      ∫ p in Cloud.level t, atMark a u f w p ∂N.N w := by
  have hi : HasValues N u f (output X f 0) := h.from_zero hf
  filter_upwards [h.cadlag,hi.jumps h.toProcess ha hf] with w hc hw t ht
  exact hw t ht _ (across_output hc hf ht)

end StableHeat.Paper
