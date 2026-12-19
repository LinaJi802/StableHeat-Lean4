import StableHeat.Bridge.Compare

/-! Uniform integrability transfers the expected approximation error. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


namespace Run
variable (R : Run a μ d)


def expenses (a : ℝ) (μ : State) (d : ℕ → ℝ) (s t : ℝ) (f : ℝ → ℝ)
    (Y : ℕ → Poisson.Field World) (n : ℕ) := charge a (single a (d n) μ s t f) (Y n)

lemma charge_ae (hs : 0 ≤ s) (hf : BB f) (hg : Plan a (stages a) t s G) (h : Matched a s t G Y) :
    ∀ᵐ w ∂dist a, st (expenses a μ d s t f Y) w ≤ 4 * charge a (R.input s t f) G w := by
  obtain ⟨B,hB⟩ := hf.bound
  have hu := R.chargeUI hs hf h
  have hh := R.strong t
  filter_upwards [hu.tracks,hh.tends,hh.integral,hh.limit_int,hh.fibres,h.equal]
    with w hw he hm hi hk hq
  have hv := residual_limit (r := charge a (R.input s t f) G w) R.ha R.hd R.vanishes B hm he
  refine le_of_tendsto_of_tendsto hw hv ?_
  filter_upwards [hk,hq] with n hn hy
  change charge a (single a (d n) μ s t f) (Y n) (w.get n) ≤ _
  unfold charge
  rw [hy]
  have hG : Measurable (G w) :=
    hg.measurable.comp (measurable_const.prodMk measurable_id')
  have hU : Measurable (panel R.u w) := R.pred_u.section w
  exact compare_charge (U := panel R.u w) (μ := μ) (w := w.get n) R.ha (R.hd n)
    hs hf.meas hB hG (fibre hg w) hU (fun z => R.u_nn z.1 w z.2) hi hn

lemma charge_transfer (hs : 0 ≤ s) (hf : BB f) (hg : Plan a (stages a) t s G)
    (h : Matched a s t G Y)
    (hb : Budget (dist a) (charge a (R.input s t f) G) C) (he : 0 < ε) :
    ∀ᶠ n in L, (∫ w, expenses a μ d s t f Y n w ∂base a) ≤ 4*C+ε := by
  have hu : UI (base a) (expenses a μ d s t f Y) := R.chargeUI hs hf h
  have hm := mst hu.meas
  have hi := hu.st_int hu.tracks hm
  have hv := hb.scale (by norm_num : (0:ℝ) ≤ 4)
  have hc := (integral_mono_ae hi hv.int (R.charge_ae hs hf hg h)).trans hv.le
  exact (hu.expect hu.tracks hm).eventually (ge_mem_nhds (hc.trans_lt (lt_add_of_pos_right _ he)))

end Run
end StableHeat.Joint

