import StableHeat.Jump.Compensator

/-! Integrability of the spatial rates at every positive heat time. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a h τ T z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma heat_budget (hx : Solution M₀ μ X u) (hh : 0 < h) (hz : 0 ≤ z) (x) :
    Budget P (heat X z h x) (Form.Z/√h*mass μ) := by
  obtain ⟨hi,he⟩ := hx.mass_bound hz
  have hm : Budget P (fun ω => mass (X z ω)) (mass μ) :=
    ⟨ae_of_all _ fun _ => mass_nn _,hi,he⟩
  refine (hm.scale (div_pos Form.Z_pos (sqrt_pos.mpr hh)).le).mono
    (heat_meas hx hz hh x) (ae_of_all _ (heat_nn X z hh x)) (ae_of_all _ fun ω => ?_)
  apply (le_abs_self _).trans
  exact bound_eval _ (φ := heatTest h x) fun y => by
    rw [abs_of_pos (heat_pos hh x y)]
    exact Heat.K_bound hh _

lemma A_budget (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Budget (zone θ P τ T) (Aₛ u v h) (area θ τ T*(Form.Z/√h*mass μ+Form.Z/√h*mass μ)) := by
  have hn := mass_nn μ
  have hp := Form.Z_pos
  exact on_states θ hx hy hτ (g := fun s x => amount X Y s h x)
    (mA hx.predictable hy.predictable measurable_id' measurable_const)
    (Aₛ_nn hh hx.nonneg hy.nonneg) (by positivity)
    (fun _ hs x => (heat_budget hx hh (hτ.trans hs) x).add (heat_budget hy hh (hτ.trans hs) x))
    fun _ _ hu hv _ => (A_eval hu hv _ _).symm

namespace Tune
variable (q : Tune) {F : Type*} [MeasurableSpace F] {s : F → Site Ω} {k : F → ℝ}

lemma mSₛ (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hs : Measurable s)
    (hk : Measurable k) : Measurable (fun r => q.Sₛ a (k r) u v (s r)) :=
  q.mS a hk hs.fst (Geometric.mdensity hu hs.snd.fst hs.snd.snd)
    (Geometric.mdensity hv hs.snd.fst hs.snd.snd)
lemma mJₛ (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hs : Measurable s)
    (hk : Measurable k) : Measurable (fun r => q.Jₛ a (k r) u v (s r)) :=
  q.mJ a hk hs.fst (Geometric.mdensity hu hs.snd.fst hs.snd.snd)
    (Geometric.mdensity hv hs.snd.fst hs.snd.snd)

lemma mwidth (a : ℝ) (hk : Measurable k) :
    Measurable (fun r => q.σ (k r)^(1-a)*k r) := by unfold σ; fun_prop

lemma width_small (ha : a ∈ Ioo (1:ℝ) 2) (hz : 0 < z) (hu : z ≤ q.B) :
    q.σ z^(1-a)*z ≤ (2*q.L)^(a-1) * z^(2-a) := by
  have hp := q.L_pos
  refine (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (by positivity) (q.σ_low hz.le hu) (sub_nonpos.mpr ha.1.le)) hz.le).trans_eq ?_
  rw [div_rpow hz.le (by positivity),show 2-a = 1-a+1 by ring,rpow_add_one hz.ne',
    show a-1 = -(1-a) by ring,rpow_neg (by positivity : 0 ≤ 2*q.L)]
  ring

lemma width_bound (ha : a ∈ Ioo (1:ℝ) 2) (hz : 0 ≤ z) :
    q.σ z^(1-a)*z ≤ (2*q.L)^(a-1) * low (2-a) q.B z + (q.δ/2)^(1-a)*z := by
  have hp := q.L_pos
  have hd := q.dp
  rcases hz.eq_or_lt with rfl|hz
  · simp [low]
  rcases le_or_gt z q.B with hu|hu
  · rw [low_eq (sub_pos.mpr ha.2) hz.le hu]
    exact le_add_of_le_of_nonneg (q.width_small ha hz hu) (by positivity)
  · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (low_nn _ _ _))
      (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_nonpos (half_pos hd) (q.σ_high hu.le) (sub_nonpos.mpr ha.1.le)) hz.le)

lemma width_int (θ : Measure ℝ) [IsFiniteMeasure θ] (hx : Solution M₀ μ X u)
    (hy : Solution M₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (T) :
    Integrable (fun w => q.σ (Aₛ u v h w)^(1-a)*Aₛ u v h w) (zone θ P τ T) := by
  have hm : Measurable (Aₛ u v h) := mA hx.predictable hy.predictable measurable_id' measurable_const
  have hi := (A_budget (T := T) θ hx hy hτ hh).int
  refine (((low_int hm (sub_nonneg.mpr ha.2.le) q.B_pos.le).const_mul ((2*q.L)^(a-1))).add
    (hi.const_mul ((q.δ/2)^(1-a)))).mono' (q.mwidth a hm).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
  have hn := Aₛ_nn hh hx.nonneg hy.nonneg w
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg (q.σ_nn hn) _) hn)]
  exact q.width_bound ha hn

lemma S_int (θ : Measure ℝ) [IsFiniteMeasure θ] (hx : Solution M₀ μ X u)
    (hy : Solution M₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (T) :
    Integrable (q.Sₛ a h u v) (zone θ P τ T) := by
  refine ((q.width_int θ hx hy ha hτ hh T).const_mul (Both.cap a*heatPow a h)).mono'
    (q.mSₛ a hx.predictable hy.predictable measurable_id' measurable_const).aestronglyMeasurable ?_
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hu hv
  rw [Real.norm_eq_abs,Sₛ,abs_of_nonneg (q.S_nn a hh hu.slice hv.slice w.1)]
  exact (q.scalar_bound ha.1 hh hu.slice hv.slice w.1).le.trans_eq (mul_left_comm _ _ _)

end Tune
end StableHeat.Jump
