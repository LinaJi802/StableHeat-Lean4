import StableHeat.Dynkin.Local

/-! The unrestricted observations and their integrable majorants. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ d e f g : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ}

def weight (φ ψ f g : ℝ → ℝ) := exp (-(pair f φ + pair g ψ))
def force (a : ℝ) (φ ψ d e f g : ℝ → ℝ) :=
  weight φ ψ f g * rate a φ ψ d e f g
def full (a : ℝ) (φ ψ d e : ℝ → ℝ) (u v : Density Ω) (w : Ω × ℝ) :=
  force a φ ψ d e (u w.2 w.1) (v w.2 w.1)
def totals (u v : Density Ω) (w : Ω × ℝ) := total (u w.2 w.1) + total (v w.2 w.1)

lemma force_bound (ha : 0 < a) (hp : Plus B φ) (hq : Plus B ψ) (hd : Bounded B d)
    (he : Bounded B e) (hf : Slice f) (hg : Slice g) :
    |force a φ ψ d e f g| ≤ (factor a B+B)*(total f+total g) := by
  have hw : |weight φ ψ f g| ≤ 1 := by
    rw [weight,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (add_nonneg (hf.pair_nn hp.nn) (hg.pair_nn hq.nn))
  rw [force,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (rate_bound ha hp hq hd he hf hg)

omit [IsProbabilityMeasure P] in
lemma uncurried (h : Predictable ℱ u) :
    Measurable (Function.uncurry fun w : Ω × ℝ => u w.2 w.1) :=
  h.meas.comp (((measurable_snd.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
lemma full_meas (hu : Predictable ℱ u) (hv : Predictable ℱ v) (a)
    (hp : Measurable φ) (hq : Measurable ψ) (hd : Measurable d) (he : Measurable e) :
    Measurable (full a φ ψ d e u v) :=
  ((pair_meas (uncurried hu) hp).add (pair_meas (uncurried hv) hq)).neg.exp.mul
    (rate_meas a (uncurried hu) (uncurried hv) hp hq hd he)

lemma totals_int_segment (h : Segment N μ X u t) (k : Segment N η Y v t) (hs : 0 ≤ s) :
    Integrable (totals u v) (clock P s t) :=
  (h.total_integrable hs).add (k.total_integrable hs)

lemma full_int (h : Segment N μ X u t) (k : Segment N η Y v t) (ha : 0 < a)
    (hp : Plus B φ) (hq : Plus B ψ) (hd : Bounded B d) (he : Bounded B e) (hs : 0 ≤ s) :
    Integrable (full a φ ψ d e u v) (clock P s t) := by
  refine ((totals_int_segment h k hs).const_mul (factor a B+B)).mono'
    (full_meas h.predictable k.predictable a hp.meas hq.meas hd.meas he.meas).aestronglyMeasurable ?_
  filter_upwards [h.slices hs,k.slices hs] with w hu hv
  rw [Real.norm_eq_abs]
  exact force_bound ha hp hq hd he hu.slice hv.slice

lemma obs_int {H : ℝ} (h : Segment N μ X u H) (k : Segment N η Y v H) (hp : Data φ) (hq : Data ψ)
    (ht : 0 ≤ t) : Integrable (fun ω => obs φ ψ (X t ω) (Y t ω)) P := by
  have hm := ((eval_meas_nn hp.meas hp.nn).comp (h.adapted t ht)).add
    ((eval_meas_nn hq.meas hq.nn).comp (k.adapted t ht))
  exact .of_bound (hm.neg.exp.mono (ℱ.le _) le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact obs_bound hp.nn hq.nn _ _)

lemma obs_limit {H : ℝ} (h : Segment N μ X u H) (k : Segment N η Y v H)
    (hl : Localization P ℱ X σ) (hk : Localization P ℱ Y τ)
    (hφ : Test φ) (hψ : Test ψ) (hp : Plus B φ) (hq : Plus B ψ) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, stoppedY φ ψ X Y (σ n) (τ n) ω t ∂P) atTop
      (𝓝 (∫ ω, obs φ ψ (X t ω) (Y t ω) ∂P)) := by
  have hm n := (h.stopped_meas hl n hφ.eval_cont (eval_meas_nn hp.meas hp.nn) ht).add
    (k.stopped_meas hk n hψ.eval_cont (eval_meas_nn hq.meas hq.nn) ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hm n).neg.exp.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact obs_bound hp.nn hq.nn _ _) ?_
  filter_upwards [hl.exhaust,hk.exhaust] with ω hs hr
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop t),hr.eventually (eventually_ge_atTop t)]
    with n hu hv
  simp only [stoppedY,min_eq_left hu,min_eq_left hv]

lemma totals_int (h : Solution N μ X u) (k : Solution N η Y v) (hs : 0 ≤ s) (t) :
    Integrable (totals u v) (clock P s t) :=
  totals_int_segment (h.segment t) (k.segment t) hs

end StableHeat.SPDE.Dynkin
