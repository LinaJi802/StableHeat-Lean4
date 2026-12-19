import StableHeat.Heat.Data

/-!
# The Dirac source as the limit of heat kernels

The uniform error on positive-time strips follows from the lower tilted
bound and the contraction of differences. This also gives time continuity.
-/
noncomputable section
namespace StableHeat.Heat
open Real Set Filter MeasureTheory Topology

variable {a L t s c η : ℝ} {f g : ℝ → ℝ}

lemma Data.ordered (h : Data f) (k : Data g) (ha : a ∈ Ioo (1:ℝ) 2)
    (he : ∀ y, f y ≤ g y) (t x) : functionV a f t x ≤ functionV a g t x := by
  rcases lt_or_ge 0 t with ht | ht
  · have e : (fun y => max (f y - g y) 0) = fun _ => (0:ℝ) :=
      funext fun y => max_eq_right (sub_nonpos.mpr (he y))
    have hi := (le_max_left _ _).trans (function_comparison ha h.toBB k.toBB h.nn k.nn ht x)
    rw [e,P_const] at hi
    exact sub_nonpos.mp hi
  · rw [functionV_nonpos ht,functionV_nonpos ht]; exact he _

lemma point_data (hL : 0 ≤ L) (ht : 0 < t) : Data (point L t) :=
  ⟨(Free.of_point hL).bb ht,(Free.of_point hL).nonneg t ht⟩

lemma pointV_data (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) :
    Data (pointV a L t) :=
  ⟨(point_mild ha hL).within.bb (Free.of_point hL) ht,(point_mild ha hL).nn _ ht⟩

lemma point_flow (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s) (ht : 0 < t) :
    functionV a (pointV a L s) t = pointV a L (t+s) :=
  flow ha (Free.of_point hL) (point_mild ha hL) hs ((pointV_data ha hL hs).mild ha) ht

lemma point_vs_heat (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s)
    (ht : 0 < t) (x) : pointV a L (t+s) x ≤ functionV a (point L s) t x := by
  rw [← point_flow ha hL hs ht]
  exact (pointV_data ha hL hs).ordered (point_data hL hs) ha
    ((point_mild ha hL).within.le _ hs) t x

lemma Cap.error_point (H : Cap a (point L) c) (hL : 0 ≤ L)
    (hs : 0 < s) (ht : 0 < t) (x) :
    |functionV a (point L s) t x - pointV a L (t+s) x| ≤ (E c s-1)*point L (t+s) x := by
  have hu := point_mild H.expnt hL
  have hp := pointV_data H.expnt hL hs
  have hd := point_data hL hs
  have hg : 0 ≤ E c s-1 := sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono H.pos hs.le)
  have he (y) : |point L s y - pointV a L s y| ≤ (E c s-1)*point L s y := by
    have hl := hu.within.le s hs y
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact le_trans (show point L s y - pointV a L s y ≤ (E c s - 1)*pointV a L s y by
      linarith only [H.lower hu hs y]) (mul_le_mul_of_nonneg_left hl hg)
  have h := (hd.distance hp H.expnt t x).trans (P_mono (hd.toBB.sub hp.toBB).norm (hd.toBB.scale _)
    he t x)
  have eq := (Free.of_point hL).advance hs (le_add_of_nonneg_left ht.le) x
  rw [add_sub_cancel_right] at eq
  rw [point_flow H.expnt hL hs ht,P_scale,eq] at h
  exact h

lemma point_est (hL : 0 ≤ L) (hs : 0 < s) (hst : s ≤ t) (x) :
    point L t x ≤ L * (Form.Z / √s) := by
  exact mul_le_mul_of_nonneg_left ((K_bound (hs.trans_le hst) _).trans
    (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos_of_pos hs) (sqrt_le_sqrt hst))) hL

lemma Cap.error_time (H : Cap a (point L) c) (hL : 0 ≤ L)
    (hs : 0 < s) (hst : s ≤ t) (hη : 0 < η) (he : η < s) (x) :
    dist (functionV a (point L η) (t-η) x) (pointV a L t x) ≤ (E c η-1)*(L*(Form.Z/√s)) := by
  have hi := H.error_point hL hη (sub_pos.mpr (he.trans_le hst)) x
  rw [sub_add_cancel] at hi
  rw [Real.dist_eq]
  exact hi.trans (mul_le_mul_of_nonneg_left (point_est hL hs hst _)
    (sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono H.pos hη.le)))

theorem point_cont (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    ContinuousAt (fun r => pointV a L r x) t := by
  obtain ⟨c,H⟩ := exists_cap ha (Free.of_point hL)
  let s := t/2
  have hs : 0 < s := by unfold s; positivity
  have hst : s < t := by unfold s; linarith
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have he : Tendsto (fun d => (E c d-1)*(L*(Form.Z/√s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [E_zero,sub_self,zero_mul] using!
      ((((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.sub_const 1).mul_const
        (L*(Form.Z/√s)))
  have hev : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < s ∧ (E c d-1)*(L*(Form.Z/√s)) < ε/3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs),
      he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with d h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨d,hd,hds,hde⟩ := hev.exists
  have hd' : 0 < d := hd
  have hlt : (E c d-1)*(L*(Form.Z/√s)) < ε/3 := hde
  let v := fun r => functionV a (point L d) (r-d) x
  have hc : Continuous v := ((point_data hL hd').continuous_time ha
    (by unfold point K; fun_prop) x).comp (continuous_id.sub continuous_const)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε/3) (by positivity)
  refine ⟨min δ (t-s),lt_min hδ (sub_pos.mpr hst),fun {r} hr => ?_⟩
  have hr' := lt_min_iff.mp hr
  have hsr : s ≤ r := by rw [Real.dist_eq] at hr'; linarith [(abs_lt.mp hr'.2).1]
  have h₁ : dist (v r) (pointV a L r x) < ε/3 :=
    (H.error_time hL hs hsr hd' hds x).trans_lt hlt
  have h₂ : dist (v t) (pointV a L t x) < ε/3 :=
    (H.error_time hL hs hst.le hd' hds x).trans_lt hlt
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (v r) (v t) _).trans_lt (by linarith only [h₁,h₂,hδ' hr'.1])

theorem kernel_limit (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    Tendsto (fun η => functionV a (point L η) t x) (𝓝[>] 0) (𝓝 (pointV a L t x)) := by
  obtain ⟨c,H⟩ := exists_cap ha (Free.of_point hL)
  have he : Tendsto (fun d => (E c d-1)*(L*(Form.Z/√t))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [E_zero,sub_self,zero_mul] using!
      ((((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.sub_const 1).mul_const
        (L*(Form.Z/√t)))
  have hi : Tendsto (fun η => pointV a L (t+η) x) (𝓝[>] 0) (𝓝 (pointV a L t x)) := by
    have hv : Tendsto (fun η => t+η) (𝓝[>] 0) (𝓝 t) := by
      simpa only [add_zero,id_eq] using!
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_add t)
    exact (point_cont ha hL ht x).tendsto.comp hv
  have hb := hi.add he
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hb
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact point_vs_heat ha hL hd ht x
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have e := (H.error_point hL hd' ht x).trans
      (mul_le_mul_of_nonneg_left (point_est hL ht (le_add_of_nonneg_right hd'.le) _)
        (sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono H.pos hd'.le)))
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) e)

end StableHeat.Heat
