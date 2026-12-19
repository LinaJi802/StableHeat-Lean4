import StableHeat.Tight.Cost

/-! Errors for the predicted value over a short time interval. All bounds are independent of the cutoff. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open Jump Poisson
variable {h ε C : ℝ} {F : ℝ → ℝ → ℝ}

def spread (a : ℝ) (μ : State) (t u : ℝ) :=
  Both.cap a * ceiling μ t * (u ^ drain a / drain a)
def allowance (ε b : ℝ) := 4*ε + 2*(1+ε⁻¹)*b

lemma spread_zero (ha : a ∈ Ioo (1:ℝ) 2) (μ t) :
    Tendsto (spread a μ t) (𝓝 0) (𝓝 0) := by
  have he : Continuous (spread a μ t) := by
    have := drain_pos ha; unfold spread; fun_prop
  simpa [spread,zero_rpow (drain_pos ha).ne'] using he.tendsto 0

lemma allowance_mono (he : 0 < ε) : Monotone (allowance ε) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

lemma heat_toll (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s < t) (hh : 0 < h) (x) :
    Budget (coins a) (fun q => toll (reward a d μ s t
      (backwards t (heatTest h x)) q.1 q.2)) (spread a μ t (t-s)) := by
  have ht := hs.trans_lt hst
  have hi := (reflected ha hst.le hh).scale
    (mul_nonneg (Both.cap_pos a).le (ceiling_nn μ t))
  let F := backwards t (heatTest h x)
  have he (r) (hr : r ∈ Ioc s t) (y) : F r y = heatTest (t-r+h) x y :=
    P_K (sub_nonneg.mpr hr.2) hh y x
  have hp (r) (hr : r ∈ Ioc s t) := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) hh
  refine estimated (H := fun ω p => toll (reward a d μ s t F ω p)) ha hd μ
    (toll_cont.measurable.comp (mreward a d μ s t (back_meas (heatTest_data hh x).meas _)))
    (fun _ _ => toll_nn _) hs (fun _ _ hp => by simp [reward,hp,toll]) hi
    (F := fun r y => |F r y| ^ a) (fun _ _ _ => rpow_nonneg (abs_nonneg _) _) ?_
    (fun _ hr y ω => mark_toll ha hd μ ω F hr y)
  intro r hr
  simp only [he r hr,abs_of_pos (heat_pos (hp r hr) _ _)]
  refine (mheat_power ha.1 μ (hs.trans_lt hr.1) (hp _ hr) x).bigger ?_
  rw [mul_right_comm (Both.cap a)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (M_ceiling μ ht (by linarith) x) (Both.cap_pos a).le)
    (heatPow_pos a (hp r hr)).le

lemma inc_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (he : 0 < ε)
    (hc : Budget (coins a) (fun q => toll (reward a d μ s t (backwards t f) q.1 q.2)) C) :
    Budget (base a) (fun ω => |increment a d μ s t f ω|) (allowance ε C) := by
  have hu := (back_aware ha hd μ hs hst hf).estimate
    (reward_known _ _ _ _ _ (back_meas hf.meas t)) hs hst (reward_time _ _ _ _ _ _) he
  refine ⟨ae_of_all _ fun _ => abs_nonneg _,(increment_int ha hd μ hs hst hf).abs,?_⟩
  rw [integral_congr_ae ((mild ha hd μ hs hst hf).mono fun _ hh => congrArg abs hh)]
  exact hu.trans (allowance_mono he hc.le)

lemma heat_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s < t) (hh : 0 < h) (x) (he : 0 < ε) :
    Budget (base a) (fun ω => |M h x (state a d μ t ω) -
      M (t-s+h) x (state a d μ s ω)|) (allowance ε (spread a μ t (t-s))) := by
  have hi := inc_estimate ha hd μ hs hst.le (heatTest_data hh x).toBB he
    (heat_toll ha hd μ hs hst hh x)
  exact hi.transfer (ae_of_all _ fun _ => by dsimp only [increment]; rw [heat_chain _ (sub_nonneg.mpr hst.le) hh x]; rfl)

lemma density_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s < t) {x}
    (hx : DensityPoint (base a) (state a d μ) (density a d μ) t x) (he : 0 < ε) :
    Budget (base a) (fun ω => |density a d μ t ω x - M (t-s) x (state a d μ s ω)|)
      (allowance ε (spread a μ t (t-s))) := by
  have hi n := heat_error ha hd μ hs hst (mesh_pos n) x he
  suffices hl : ∀ᵐ ω ∂base a, Tendsto (fun n => |M (mesh n) x (state a d μ t ω) -
      M (t-s+mesh n) x (state a d μ s ω)|) atTop
        (𝓝 |density a d μ t ω x - M (t-s) x (state a d μ s ω)|) from
    let H := fatou_bound (fun n => (hi n).int) (fun n => (hi n).nn) hl (fun n => (hi n).le)
    ⟨ae_of_all _ (fun _ => abs_nonneg _),H.1,H.2⟩
  filter_upwards [hx.2] with ω hw
  have hu : Tendsto (fun n => t-s+mesh n) atTop (𝓝 (t-s)) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin mesh_limit).const_add (t-s)
  exact (hw.sub ((M_time _ (sub_pos.mpr hst) x).tendsto.comp hu)).abs

end StableHeat.Cut
