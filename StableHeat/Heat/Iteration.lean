import StableHeat.Heat.Tilt

/-! Monotone iteration and dominated convergence along the heat semigroup. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology

variable {Q F G u v : SpaceTime} {a c t : ℝ} {h : ℝ → ℝ}

lemma J_mono (hQ : Free Q) (hh : Rate h) (hF : Control F Q h) (hG : Control G Q h)
    (ht : 0 < t) (hfg : ∀ s ∈ Ioc (0:ℝ) t, ∀ y, F s y ≤ G s y) (x : ℝ) :
    J F t x ≤ J G t x := by
  apply integral_mono_ae (hF.back_integrable hQ hh ht _) (hG.back_integrable hQ hh ht _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact P_mono (hF.bb hQ hs.1) (hG.bb hQ hs.1) (hfg _ hs) _ _

lemma P_tendsto {f : ℕ → ℝ → ℝ} {g B : ℝ → ℝ}
    (hf : ∀ n, Measurable (f n)) (hb : BB B) (h : ∀ n x, |f n x| ≤ B x)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (t x : ℝ) :
    Tendsto (fun n => P t (f n) x) atTop (𝓝 (P t g x)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => B (x+√t*y))
  · exact fun n => ((hf n).comp (by fun_prop : Measurable
      (fun y => x+√t*y))).aestronglyMeasurable
  · exact hb.integral _ _
  · exact fun n => .of_forall fun y => by rw [Real.norm_eq_abs]; exact h _ _
  · exact .of_forall fun y => hl _

lemma J_tendsto {f : ℕ → SpaceTime} (hQ : Free Q) (hh : Rate h)
    (hF : ∀ n, Control (f n) Q h) (hl : ∀ s > 0, ∀ y, Tendsto (fun n => f n s y)
      atTop (𝓝 (G s y))) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n => J (f n) t x) atTop (𝓝 (J G t x)) := by
  apply tendsto_integral_of_dominated_convergence (fun s => h s*Q t x)
  · exact fun n => (back_meas (hF n).meas t x).aestronglyMeasurable
  · exact (hh.set ht).mul_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact (hF n).bound_back hQ hs.1 hs.2 _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact P_tendsto (fun n => slice (hF n).meas s) ((hQ.bb hs.1).scale _)
      (fun n => (hF n).bound _ hs.1) (hl s hs.1) _ _

def step (a c : ℝ) (Q u : SpaceTime) (t x : ℝ) := (Q t x + J (tilted a c u) t x) / E c t
def iter (a c : ℝ) (Q : SpaceTime) : ℕ → SpaceTime
  | 0 => fun _ _ => 0
  | n+1 => step a c Q (iter a c Q n)
def limit (a c : ℝ) (Q : SpaceTime) (t x : ℝ) := ⨆ n, iter a c Q n t x

namespace Cap
variable (H : Cap a Q c)
include H

lemma step_within (hu : Within Q u) : Within Q (step a c Q u) := by
  have hb := H.tilted_bound hu
  refine ⟨(H.free.meas.add (J_meas hb.meas)).div ((E_cont c).measurable.comp measurable_fst),?_,?_⟩
  · intro t ht x
    apply div_nonneg (add_nonneg (H.free.nonneg t ht x) _) (E_pos _ _).le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact P_nonneg (H.tilted_nn hu hs.1) _ _
  · intro t ht x
    have h := (le_abs_self _).trans (hb.J_bound H.free (Ek_rate H.pos) ht x)
    rw [(E_factor H.pos).integral ht.le,E_zero] at h
    rw [step,div_le_iff₀ (E_pos _ _)]
    linarith

lemma step_le (hu : Within Q u) (hv : Within Q v) (h : ∀ t > 0, ∀ x, u t x ≤ v t x)
    (ht : 0 < t) (x : ℝ) : step a c Q u t x ≤ step a c Q v t x := by
  apply div_le_div_of_nonneg_right _ (E_pos _ _).le
  exact add_le_add le_rfl (J_mono H.free (Ek_rate H.pos) (H.tilted_bound hu) (H.tilted_bound hv)
    ht (fun s hs y => H.tilted_le hu hv hs.1 y (h _ hs.1 y)) _)

lemma iterate (n : ℕ) : Within Q (iter a c Q n) := by
  induction n with
  | zero => exact ⟨measurable_const,fun _ _ _ => le_rfl,H.free.nonneg⟩
  | succ n ih => exact H.step_within ih

lemma mono_iter (ht : 0 < t) (x) : Monotone fun n => iter a c Q n t x := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing t x with
  | zero => exact (H.iterate 1).nn t ht x
  | succ n ih =>
    exact H.step_le (H.iterate n) (H.iterate (n+1)) (fun _ h _ => ih h _) ht x

lemma tendsto (ht : 0 < t) (x) :
    Tendsto (fun n => iter a c Q n t x) atTop (𝓝 (limit a c Q t x)) :=
  tendsto_atTop_ciSup (H.mono_iter ht x)
    ⟨Q t x,forall_mem_range.mpr (fun n => (H.iterate n).le t ht x)⟩

lemma limit_within : Within Q (limit a c Q) :=
  ⟨Measurable.iSup (fun n => (H.iterate n).meas),
   fun _ ht x => ge_of_tendsto (H.tendsto ht x) (.of_forall fun n => (H.iterate n).nn _ ht _),
   fun _ ht x => le_of_tendsto (H.tendsto ht x) (.of_forall fun n => (H.iterate n).le _ ht _)⟩

theorem solution : Mild a Q (limit a c Q) := by
  apply H.untilt H.limit_within
  intro t ht x
  have hl : ∀ s > 0, ∀ y, Tendsto (fun n => tilted a c (iter a c Q n) s y)
      atTop (𝓝 (tilted a c (limit a c Q) s y)) := by
    intro s hs y
    have hh := H.tendsto hs y
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hh).sub
      (hh.rpow_const (.inr (zero_lt_one.trans H.expnt.1).le)))
  have hj := J_tendsto H.free (Ek_rate H.pos) (fun n => H.tilted_bound (H.iterate n)) hl ht x
  have he := (tendsto_const_nhds (x := Q t x)).add hj
  have hl' := (H.tendsto ht x).comp (tendsto_add_atTop_nat 1)
  have eq : Tendsto (fun n => Q t x + J (tilted a c (iter a c Q n)) t x) atTop
      (𝓝 (weighted c (limit a c Q) t x)) := by
    apply ((tendsto_const_nhds (x := E c t)).mul hl').congr'
    filter_upwards with n
    change E c t * iter a c Q (n+1) t x = _
    rw [iter,step,mul_div_cancel₀ _ (E_pos _ _).ne']
  exact tendsto_nhds_unique eq he

end Cap

theorem existence (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) : ∃ u, Mild a Q u := by
  obtain ⟨c,H⟩ := exists_cap ha hQ
  exact ⟨_,H.solution⟩

end StableHeat.Heat
