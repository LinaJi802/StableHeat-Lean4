import StableHeat.Forecast.Bounds
import StableHeat.Strong.Distance

/-! Strong tracking is closed under uniform mean L¹ approximation. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
open Function
variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → E → ℝ} {x y : Sample Ω → E → ℝ} {C ε : ℝ}


open Joint.Clock

omit [IsProbabilityMeasure P] in
lemma summable_errors {g : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (g n)) (hn : ∀ n w, 0 ≤ g n w)
    (hb : ∀ n, Budget P (g n) (rate n)) :
    ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (𝓝 0) := by
  obtain ⟨B,_,h⟩ := series (μ := P) hm hn (fun n => (hb n).cap.trans_eq (rate_cap _))
  exact h.mono fun _ h => h.2

lemma close_distance {f : ℕ → E → ℝ} {g : ℕ → ℕ → E → ℝ} {u : E → ℝ}
    {v : ℕ → E → ℝ} {c : ℕ → ℝ} (hf : ∀ᶠ n in L, Integrable (f n) ν)
    (hg : ∀ j, ∀ᶠ n in L, Integrable (g j n) ν) (hu : Integrable u ν) (hv : ∀ j, Integrable (v j) ν)
    (h₁ : ∀ j, Tendsto (fun n => delta ν (f n) (g j n)) L (𝓝 (c j)))
    (h₂ : ∀ j, Tendsto (fun n => delta ν (g j n) (v j)) L (𝓝 0))
    (h₃ : Tendsto (fun j => delta ν (u) (v j)) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => delta ν (f n) u) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/4 := by positivity
  obtain ⟨j,hj,hj'⟩ := ((hc.eventually (gt_mem_nhds he')).and
    (h₃.eventually (gt_mem_nhds he'))).exists
  have hh : c j < ε/2 := by linarith
  filter_upwards [hf,hg j,(h₁ j).eventually (gt_mem_nhds hh),
    (h₂ j).eventually (gt_mem_nhds he')] with n hi hk hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (delta_nn _ _ _)]
  rw [delta_symm ν u] at hj'
  linarith only [hj',hn,hn',delta_tri hi hk hu,delta_tri hk (hv j) hu]

variable [SFinite ν]

theorem Strong.close (hm : ∀ n, Measurable (uncurry (X n))) (hx : Measurable (uncurry x))
    (hi : ∀ n, ∀ᵐ ω ∂P, Integrable (X n ω) ν) (hj : ∀ᵐ w ∂law P, Integrable (x w) ν)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ Y y, Strong P ν Y y ∧
      (∀ n, Budget P (fun ω => delta ν (X n ω) (Y n ω)) ε) ∧
      Budget (law P) (fun w => delta ν (x w) (y w)) ε) :
    Strong P ν X x := by
  choose Y y hs h₁ h₂ using fun j => hb (rate j) (rate_pos j)
  let d := fun j n ω => delta ν (X n ω) (Y j n ω)
  have md (j n) : Measurable (d j n) := mdelta (hm n) ((hs j).meas n)
  have he (j) := tracks_budget (md j) (h₁ j)
  have hs₁ := summable_errors (fun j => mdelta (ν := ν) hx (hs j).limit_meas)
    (fun _ _ => delta_nn _ _ _) h₂
  have hs₂ : ∀ᵐ w ∂law P, Tendsto (fun j => st (d j) w) atTop (𝓝 0) := by
    refine summable_errors (fun j => mst (md j)) (fun j w => ?_) (fun j => (he j).2)
    unfold st
    split
    · rename_i hw
      have ht := st_limit hw
      rw [st,ite_eq_left hw] at ht
      exact ge_of_tendsto' ht fun _ => delta_nn _ _ _
    · exact le_rfl
  refine ⟨hm,hx,hi,hj,?_⟩
  filter_upwards [points hi,hj,hs₁,hs₂,ae_all_iff.mpr (fun j => (hs j).fibres),
    ae_all_iff.mpr (fun j => (hs j).limit_int),ae_all_iff.mpr (fun j => (he j).1),
    ae_all_iff.mpr (fun j => (hs j).tends)] with w hf hu hv hw hY hy hc ht
  exact close_distance (g := fun j n => Y j n (w.get n)) hf hY hu hy hc ht hv hw

theorem Strong.by_prod (hm : ∀ n, Measurable (uncurry (X n))) (hx : Measurable (uncurry x))
    (hi : ∀ n, ∀ᵐ ω ∂P, Integrable (X n ω) ν) (hj : ∀ᵐ w ∂law P, Integrable (x w) ν)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ Y y, Strong P ν Y y ∧
      (∀ n, Budget (ν.prod P) (fun q => |X n q.2 q.1 - Y n q.2 q.1|) ε) ∧
      Budget (ν.prod (law P)) (fun q => |x q.2 q.1 - y q.2 q.1|) ε) :
    Strong P ν X x := by
  refine Strong.close hm hx hi hj fun ε he => ?_
  obtain ⟨Y,y,hs,hn,hl⟩ := hb ε he
  exact ⟨Y,y,hs,fun n => (hn n).integrate,hl.integrate⟩

end StableHeat.Loeb
