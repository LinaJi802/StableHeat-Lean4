import StableHeat.Joint.Cadlag

/-! Short-time bounds identify each deterministic-time marginal of the càdlàg extension. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma pass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (he : ∀ᵐ w ∂P, Tendsto (fun n => G n w) atTop (𝓝 (Z w)))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Budget P (G n) (C + ε)) : Budget P Z C := by
  have hu (ε : ℝ) (hε : 0 < ε) : Budget P Z (C+ε) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hb _ hε)
    have hi (n : ℕ) := hN (n+N) (by omega)
    have hl : ∀ᵐ w ∂P, Tendsto (fun n => G (n+N) w) atTop (𝓝 (Z w)) :=
      he.mono fun w hw => hw.comp (tendsto_add_atTop_nat _)
    have hn : 0 ≤ᵐ[P] Z := by
      filter_upwards [hl,ae_all_iff.mpr (fun n => (hi n).nn)] with w hw hh
      exact ge_of_tendsto' hw hh
    obtain ⟨h,h'⟩ := fatou_bound (fun n => (hi n).int) (fun n => (hi n).nn) hl (fun n => (hi n).le)
    exact ⟨hn,h,h'⟩
  exact ⟨(hu 1 one_pos).nn,(hu 1 one_pos).int,le_of_forall_pos_le_add fun ε he => (hu ε he).le⟩

lemma allowance_small {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ i in l, Cut.allowance (ε/8) (u i) ≤ ε := by
  have hi : Continuous (Cut.allowance (ε/8)) := by unfold Cut.allowance; fun_prop
  exact ((hi.tendsto 0).comp hu).eventually (ge_mem_nhds (by unfold Cut.allowance; linarith))

lemma cut_inc (ha : a ∈ Ioo (1:ℝ) 2) {δ : ℝ} (hd : 0 < δ) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (hb : ∀ x, |f x| ≤ C) (he : 0 < ε) :
    Budget (base a) (fun ω => |Cut.increment a δ μ s t f ω|)
      (Cut.allowance ε ((t-s)*(C^a * mass μ))) :=
  Cut.inc_estimate ha hd μ hs hst hf he (Cut.bounded_toll ha hd μ hs hst
    (Cut.back_meas hf.meas _) (fun _ => P_bound hb _))

namespace Run
variable (R : Run a μ d)

lemma error (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ C) (he : 0 < ε) :
    Budget (dist a) (fun w => |eval (R.X t w) f - eval (R.X s w) (P (t-s) f)|)
      (Cut.allowance ε ((t-s)*(C^a * mass μ))) := by
  have hh := ((R.read (hs.trans hst) hf hc).sub (R.read hs (hf.propagate (t-s))
    (P_cont hf hc _))).abs
  refine hh.fatou (mabs fun n => ((R.evalUI (hs.trans hst) hf).meas n).sub
    ((R.evalUI hs (hf.propagate _)).meas n))
    (continuous_abs.measurable.comp
      (((eval_meas hf).comp (R.meas (hs.trans hst))).sub
        ((eval_meas (hf.propagate _)).comp (R.meas hs)))) ?_
  exact Eventually.of_forall fun n => cut_inc R.ha (R.hd n) μ hs hst hf hb he

lemma probe_eq (ht : 0 ≤ t) (hh : 0 < h) (x) :
    ∀ᵐ w ∂dist a, M h x (R.path t w) = M h x (R.X t w) := by
  obtain ⟨q,hq,hu⟩ := from_above t
  let G := fun n w => |M h x (R.X (q n) w) - M ((q n:ℝ)-t+h) x (R.X t w)|
  have hh' := heatTest_data hh x
  obtain ⟨C,hC⟩ := hh'.bound
  have hb : Budget (dist a) (fun w => |M h x (R.path t w) - M h x (R.X t w)|) 0 := by
    refine pass (G := G) ?_ fun ε he => ?_
    · have hr : Tendsto (fun n => (q n:ℝ)) atTop (right t) := tendsto_nhdsWithin_iff.mpr
        ⟨hu,Eventually.of_forall fun n => ⟨⟨_,rfl⟩,hq n⟩⟩
      have hv := (hu.sub_const t).add_const h
      rw [sub_self,zero_add] at hv
      filter_upwards [R.skeleton] with w hw
      exact ((((M_cont hh x).tendsto _).comp ((hw.extended ht).comp hr)).sub
        ((Cut.M_time _ hh x).tendsto.comp hv)).abs
    · have hv := (hu.sub_const t).mul_const (C^a * mass μ)
      rw [sub_self,zero_mul] at hv
      filter_upwards [allowance_small hv he] with n hn
      have hi := R.error ht (hq n).le hh'.toBB (heat_cont _ _) hC
        (show 0 < ε/8 by positivity)
      simp_rw [Cut.heat_chain _ (sub_nonneg.mpr (hq n).le) hh _] at hi
      rw [zero_add]
      exact hi.bigger hn
  have hv := (integral_eq_zero_iff_of_nonneg_ae hb.nn hb.int).mp
    (le_antisymm hb.le (integral_nonneg_of_ae hb.nn))
  exact hv.mono fun _ hw => sub_eq_zero.mp (abs_eq_zero.mp hw)

theorem modification (ht : 0 ≤ t) : R.path t =ᵐ[dist a] R.X t := by
  have hh (n : ℕ) (q : ℚ) := R.probe_eq ht (mesh_pos n) q
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))] with w hw
  exact identify hw

end Run
end StableHeat.Joint
