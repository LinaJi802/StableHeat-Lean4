import StableHeat.End.Contraction

/-! A bound on the compensator near the initial time using an arbitrary
fixed smoothing. This will be optimized after spatial integration. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable (q : Tune) {a h s T : ℝ} {f g : ℝ → ℝ}

lemma crude_rate (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 320*Both.cap a*heatPow a h *
      (cutoffCost q a+(q.δ/2)^(1-a)*A h x f g) := by
  have hn := A_nn hh hf.nn hg.nn x
  have ht := (toll_budget q ha hh hf hg x).scale (by norm_num : (0:ℝ) ≤ 5)
  refine (integral_mono_ae (q.charge_budget ha hh hf hg x).int ht.int ?_).trans (ht.le.trans ?_)
  · filter_upwards [no_impact (zero_lt_one.trans ha.1) hh hf hg x,
      Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp hz
    have hw (z : ℝ) : |z*p.2| = |z| * p.2 := by rw [abs_mul,abs_of_pos hz]
    rcases hn.eq_or_lt with he|hu
    · have hu := hp he.symm
      have hv := mul_le_mul_of_nonneg_right (abs_minus a hh hf hg x p.1) hz.le
      rw [← hw,hu,abs_nonpos_iff] at hv
      simp [Tune.charge,Tune.localRem,hu,hv,toll,cost]
    · have he := mul_le_mul_of_nonneg_right (abs_minus a hh hf hg x p.1) hz.le
      rw [← hw] at he
      exact (le_abs_self _).trans (q.rem_cost (D h x f g) hu.le (q.σ_pos hu) le_rfl he)
  · linarith only [mul_le_mul_of_nonneg_left (width_linear q ha hn)
      (mul_pos (Both.cap_pos a) (heatPow_pos a hh)).le]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma mean_heat (hx : Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s)
    (hh : 0 < h) (x) : (∫ ω, heat X s h x ω ∂P) = M (s+h) x μ := by
  unfold heat M
  rw [hx.mean ha (heatTest_data hh x) hs]
  exact integral_congr_ae (ae_of_all _ fun _ => P_K hs hh _ _)

def atTime (P : Measure Ω) (X : Path Ω) (u : Density Ω) (s : ℝ) :=
  ∀ᵐ ω ∂P, Represents (X s ω) (u s ω)

lemma early_point (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hf : atTime P X u s) (hg : atTime P Y v s) (hh : 0 < h) (x) :
    rate q P a u v s h x ≤ 320*Both.cap a*heatPow a h *
      (cutoffCost q a + (q.δ/2)^(1-a)*(2*M (s+h) x μ)) := by
  have hi := (heat_budget hx hh hs x).int
  have hj := (heat_budget hy hh hs x).int
  have hk : Integrable (amount X Y s h x) P := hi.add hj
  have hw : Integrable (fun ω => cutoffCost q a + (q.δ/2)^(1-a)*amount X Y s h x ω) P :=
    (integrable_const _).add (hk.const_mul _)
  refine (integral_mono_of_nonneg ?_ (hw.const_mul (320*Both.cap a*heatPow a h)) ?_).trans_eq ?_
  · filter_upwards [hf,hg] with ω hu hv
    exact q.J_nn a hh hu.slice hv.slice x
  · filter_upwards [hf,hg] with ω hu hv
    have he := crude_rate q ha hh hu.slice hv.slice x
    have heq : A h x (u s ω) (v s ω) = amount X Y s h x ω := A_eval hu hv _ _
    rw [heq] at he
    exact he
  · rw [integral_const_mul,integral_add (integrable_const _) (hk.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    unfold amount
    rw [integral_add hi hj,mean_heat hx ha hs hh,mean_heat hy ha hs hh,two_mul]

end StableHeat.Physical
