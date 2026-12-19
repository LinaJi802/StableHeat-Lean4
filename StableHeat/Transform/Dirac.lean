import StableHeat.Secant.Fields
import StableHeat.Heat.PointLimit

/-! Regularizing the background and point source simultaneously. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


namespace Input
variable (H : Input a L f)
include H

lemma data (hs : 0 < s) : Data (input L f s) :=
  ⟨H.raw.bb hs,H.raw.nonneg _ hs⟩
lemma evolved (hs : 0 < s) : Data (Y a L f s) := ⟨H.bb hs,H.nn hs⟩
lemma cont (hf : Continuous f) (t) : Continuous (input L f t) := by
  obtain ⟨B,hB⟩ := H.hf.bound
  have hp : Continuous (P t f) := continuous_of_dominated
    (F := fun x y => f (x+√t*y)) (bound := fun _ => B)
    (fun x => (H.hf.integral t x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hB _)
    (integrable_const _) (ae_of_all _ fun _ => by fun_prop)
  unfold input K
  fun_prop

lemma limit_bound (hs : 0 < s) : ∃ B, ∀ t ≥ s, ∀ x, input L f t x ≤ B := by
  obtain ⟨B,hB,hb⟩ := H.raw.growth
  refine ⟨B*size s,fun t ht x => (hb t (hs.trans_le ht) x).trans ?_⟩
  unfold size
  gcongr

lemma response (hs : 0 < s) (ht : 0 < t) :
    functionV a (Y a L f s) t = Y a L f (t+s) :=
  Heat.flow H.ha H.raw H.mild hs ((H.evolved hs).mild H.ha) ht

lemma error (A : Cap a (input L f) c) (hs : 0 < s) (ht : 0 < t) (x) :
    |functionV a (input L f s) t x - Y a L f (t+s) x| ≤ (E c s-1)*input L f (t+s) x := by
  have hp := H.evolved hs
  have hd := H.data hs
  have hg : 0 ≤ E c s-1 := sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono A.pos hs.le)
  have he (y) : |input L f s y - Y a L f s y| ≤ (E c s-1)*input L f s y := by
    have hl := H.mild.within.le s hs y
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact le_trans (show input L f s y - Y a L f s y ≤ (E c s - 1)*Y a L f s y by
      linarith only [A.lower H.mild hs y]) (mul_le_mul_of_nonneg_left hl hg)
  have h := (hd.distance hp H.ha t x).trans (P_mono (hd.toBB.sub hp.toBB).norm (hd.toBB.scale _)
    he t x)
  have eq := H.raw.advance hs (le_add_of_nonneg_left ht.le) x
  rw [add_sub_cancel_right] at eq
  rw [H.response hs ht,P_scale,eq] at h
  exact h

lemma error_time {B : ℝ} (A : Cap a (input L f) c) (hb : ∀ t ≥ s, ∀ x, input L f t x ≤ B)
    (_hs : 0 < s) (hst : s ≤ t) (hd : 0 < d) (he : d < s) (x) :
    dist (functionV a (input L f d) (t-d) x) (Y a L f t x) ≤ (E c d-1)*B := by
  have hi := H.error A hd (sub_pos.mpr (he.trans_le hst)) x
  rw [sub_add_cancel] at hi
  rw [Real.dist_eq]
  exact hi.trans (mul_le_mul_of_nonneg_left (hb _ hst _)
    (sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono A.pos hd.le)))

lemma time (hf : Continuous f) (ht : 0 < t) (x) :
    ContinuousAt (fun r => Y a L f r x) t := by
  obtain ⟨c,A⟩ := exists_cap H.ha H.raw
  let s := t/2
  have hs : 0 < s := by unfold s; positivity
  have hst : s < t := by unfold s; linarith
  obtain ⟨B,hb⟩ := H.limit_bound hs
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have he : Tendsto (fun d => (E c d-1)*(B)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [E_zero,sub_self,zero_mul] using!
      ((((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.sub_const 1).mul_const
        (B))
  have hev : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < s ∧ (E c d-1)*(B) < ε/3 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs),
      he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with d h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨d,hd,hds,hde⟩ := hev.exists
  have hd' : 0 < d := hd
  have hlt : (E c d-1)*(B) < ε/3 := hde
  let v := fun r => functionV a (input L f d) (r-d) x
  have hc : Continuous v := ((H.data hd').continuous_time H.ha
    (H.cont hf d) x).comp (continuous_id.sub continuous_const)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε/3) (by positivity)
  refine ⟨min δ (t-s),lt_min hδ (sub_pos.mpr hst),fun {r} hr => ?_⟩
  have hr' := lt_min_iff.mp hr
  have hsr : s ≤ r := by rw [Real.dist_eq] at hr'; linarith [(abs_lt.mp hr'.2).1]
  have h₁ : dist (v r) (Y a L f r x) < ε/3 :=
    (H.error_time A hb hs hsr hd' hds x).trans_lt hlt
  have h₂ : dist (v t) (Y a L f t x) < ε/3 :=
    (H.error_time A hb hs hst.le hd' hds x).trans_lt hlt
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (v r) (v t) _).trans_lt (by linarith only [h₁,h₂,hδ' hr'.1])

lemma dirac_limit (hf : Continuous f) (ht : 0 < t) (x) :
    Tendsto (fun d => functionV a (input L f d) t x) (𝓝[>] 0) (𝓝 (Y a L f t x)) := by
  obtain ⟨c,A⟩ := exists_cap H.ha H.raw
  obtain ⟨B,hb⟩ := H.limit_bound ht
  have he : Tendsto (fun d => (E c d-1)*B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [E_zero,sub_self,zero_mul] using!
      ((((E_cont c).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.sub_const 1).mul_const B)
  have hi : Tendsto (fun η => Y a L f (t+η) x) (𝓝[>] 0) (𝓝 (Y a L f t x)) := by
    have hv : Tendsto (fun η => t+η) (𝓝[>] 0) (𝓝 t) := by
      simpa only [add_zero,id_eq] using!
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_add t)
    exact (H.time hf ht x).tendsto.comp hv
  have hy := hi.sub he
  have hz := hi.add he
  rw [sub_zero] at hy
  rw [add_zero] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hy hz
  all_goals
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have e := (H.error A hd' ht x).trans
      (mul_le_mul_of_nonneg_left (hb _ (le_add_of_nonneg_right hd'.le) _)
        (sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono A.pos hd'.le)))
    linarith only [(abs_le.mp e).1,(abs_le.mp e).2]

end Input
end StableHeat.Mix
