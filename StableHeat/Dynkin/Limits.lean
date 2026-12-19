import StableHeat.Dynkin.Compact

/-! Stability of the full two-solution formula under bounded pointwise
limits of the tests and their generator terms. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat
variable {a B s t : ℝ} {φ ψ f g d e : ℝ → ℝ} {p q j k : ℕ → ℝ → ℝ}

structure Approx (B : ℝ) (p : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) : Prop where
  bound : ∀ n, Bounded B (p n)
  limit : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (φ x))

structure Positive (B : ℝ) (p : ℕ → ℝ → ℝ) (φ : ℝ → ℝ) : Prop extends Approx B p φ where
  nn : ∀ n x, 0 ≤ p n x

lemma Positive.plus (h : Positive B p φ) (n) : Plus B (p n) := ⟨h.bound n,h.nn n⟩

lemma Approx.pair (h : Approx B p φ) (hf : Slice f) :
    Tendsto (fun n => SPDE.pair f (p n)) atTop (𝓝 (SPDE.pair f φ)) := by
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (hf.integral (h.bound n).bb).aestronglyMeasurable) (hf.int.mul_const B)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nn x)]
    exact mul_le_mul_of_nonneg_left ((h.bound n).norm x) (hf.nn x)
  · exact ae_of_all _ fun x => (h.limit x).const_mul _

lemma Approx.eval (h : Approx B p φ) (μ) : Tendsto (fun n => SPDE.eval μ (p n))
    atTop (𝓝 (SPDE.eval μ φ)) :=
  eval_limit μ (fun n => (h.bound n).meas) (fun n => (h.bound n).norm) h.limit

lemma energy_limit (ha : 0 < a) (hp : Positive B p φ) (hq : Positive B q ψ)
    (hf : Slice f) (hg : Slice g) :
    Tendsto (fun n => energy a (p n) (q n) f g) atTop (𝓝 (energy a φ ψ f g)) := by
  apply tendsto_integral_of_dominated_convergence _ _ ((hf.int.add hg.int).const_mul (factor a B))
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact amp_bound ha (hp.plus n) (hq.plus n) hf.nn hg.nn x
  · filter_upwards with x
    exact (((hp.limit x).mul_const _).add ((hq.limit x).mul_const _)).rpow_const (.inr ha.le)
  · intro n
    have hm : Measurable (fun x => amp a (p n) (q n) f g x ^ a) :=
      ((((hp.bound n).meas.mul (hf.meas.pow_const _)).add
        ((hq.bound n).meas.mul (hg.meas.pow_const _)))).pow_const _
    exact hm.aestronglyMeasurable

lemma force_limit (ha : 0 < a) (hp : Positive B p φ) (hq : Positive B q ψ)
    (hj : Approx B j d) (hk : Approx B k e) (hf : Slice f) (hg : Slice g) :
    Tendsto (fun n => force a (p n) (q n) (j n) (k n) f g) atTop
      (𝓝 (force a φ ψ d e f g)) :=
  ((hp.pair hf).add (hq.pair hg)).neg.rexp.mul ((energy_limit ha hp hq hf hg).sub
    ((hj.pair hf).add (hk.pair hg)))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ}
  {X Y : Path Ω} {μ η : State} {u v : Density Ω}

lemma obs_converges {H : ℝ} (hx : Segment N μ X u H) (hy : Segment N η Y v H)
    (hp : Positive B p φ) (hq : Positive B q ψ) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, obs (p n) (q n) (X t ω) (Y t ω) ∂P) atTop
      (𝓝 (∫ ω, obs φ ψ (X t ω) (Y t ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (obs_int hx hy ⟨(hp.bound n).bb,hp.nn n⟩
      ⟨(hq.bound n).bb,hq.nn n⟩ ht).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact obs_bound (hp.nn n) (hq.nn n) _ _
  · exact ae_of_all _ fun ω => ((hp.eval (X t ω)).add (hq.eval (Y t ω))).neg.rexp

theorem limit (hx : Segment N μ X u t) (hy : Segment N η Y v t) (ha : 0 < a)
    (hp : Positive B p φ) (hq : Positive B q ψ) (hj : Approx B j d) (hk : Approx B k e)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ∀ n, Formula P X Y u v a s t (p n) (q n) (j n) (k n)) :
    Formula P X Y u v a s t φ ψ d e := by
  have hl : Tendsto (fun n => ∫ w, full a (p n) (q n) (j n) (k n) u v w ∂clock P s t)
      atTop (𝓝 (∫ w, full a φ ψ d e u v w ∂clock P s t)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (full_int hx hy ha (hp.plus n) (hq.plus n) (hj.bound n) (hk.bound n) hs).aestronglyMeasurable)
      ((totals_int_segment hx hy hs).const_mul (factor a B+B)) ?_ ?_
    · intro n
      filter_upwards [hx.slices hs,hy.slices hs] with w hh hg
      rw [Real.norm_eq_abs]
      exact force_bound ha (hp.plus n) (hq.plus n) (hj.bound n) (hk.bound n) hh.slice hg.slice
    · filter_upwards [hx.slices hs,hy.slices hs] with w hh hg
      exact force_limit ha hp hq hj hk hh.slice hg.slice
  exact tendsto_nhds_unique (((obs_converges hx hy hp hq (hs.trans hst)).sub
    (obs_converges hx hy hp hq hs)).congr' (.of_forall h)) hl

end StableHeat.SPDE.Dynkin
