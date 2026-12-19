import StableHeat.Jet.Algebra

/-!
# Expectation identity on a finite collection of coordinates

The observations at the two endpoints, the pair of current state and
drift, and the pair of pre-jump state and jump have three distinct
integration spaces. A controlled limit passes through all four terms.
-/
noncomputable section
namespace StableHeat.Jet
open Set Real Filter Topology MeasureTheory
variable {ι Ω W J : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace J]

structure Sample (ι Ω W J : Type*) [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace J] where
  P : Measure Ω
  time : Measure W
  marks : Measure J
  left : Ω → Vec ι
  right : Ω → Vec ι
  state : W → Vec ι
  drift : W → Vec ι
  pre : J → Vec ι
  jump : J → Vec ι

namespace Sample

structure Valid (S : Sample ι Ω W J) : Prop where
  finite : IsFiniteMeasure S.P
  left : ∀ᵐ ω ∂S.P, 0 ≤ S.left ω
  right : ∀ᵐ ω ∂S.P, 0 ≤ S.right ω
  state : ∀ᵐ w ∂S.time, 0 ≤ S.state w
  pre : ∀ᵐ z ∂S.marks, 0 ≤ S.pre z
  jump : ∀ᵐ z ∂S.marks, 0 ≤ S.jump z
  driftInt : Integrable (fun w => ‖S.drift w‖) S.time
  jumpInt : Integrable (fun z => cost ‖S.jump z‖) S.marks

structure Law (S : Sample ι Ω W J) (F : Test ι) : Prop where
  left : Integrable (fun ω => F.val (S.left ω)) S.P
  right : Integrable (fun ω => F.val (S.right ω)) S.P
  drift : Integrable (fun w => F.dir (S.state w) (S.drift w)) S.time
  jumps : Integrable (fun z => F.rem (S.pre z) (S.jump z)) S.marks
  identity : (∫ ω, F.val (S.right ω) ∂S.P) - (∫ ω, F.val (S.left ω) ∂S.P) =
    (∫ w, F.dir (S.state w) (S.drift w) ∂S.time) + ∫ z, F.rem (S.pre z) (S.jump z) ∂S.marks

variable {S : Sample ι Ω W J} {F G : Test ι} {p : ℕ → Test ι} {C : ℝ}

namespace Law

omit [Fintype ι] in
lemma add (h : Law S F) (k : Law S G) : Law S (F+G) := by
  refine ⟨h.left.add k.left,h.right.add k.right,h.drift.add k.drift,?_,?_⟩
  · simp only [Test.rem_add]; exact h.jumps.add k.jumps
  · simp only [Test.add_val,Test.add_dir,Test.rem_add]
    rw [integral_add h.right k.right,integral_add h.left k.left,
      integral_add h.drift k.drift,integral_add h.jumps k.jumps]
    linarith only [h.identity,k.identity]

omit [Fintype ι] in
lemma scale (h : Law S F) (c : ℝ) : Law S (c • F) := by
  refine ⟨h.left.const_mul c,h.right.const_mul c,h.drift.const_mul c,?_,?_⟩
  · simp only [Test.rem_smul]; exact h.jumps.const_mul c
  · simp only [Test.smul_val,Test.smul_dir,Test.rem_smul,integral_const_mul]
    rw [← mul_sub,h.identity,mul_add]

lemma pass_integral {A : Type*} [MeasurableSpace A] {M : Measure A}
    {f : ℕ → A → ℝ} {g b : A → ℝ} (hi : ∀ n, Integrable (f n) M)
    (hb : Integrable b M) (hd : ∀ n, ∀ᵐ w ∂M, |f n w| ≤ b w)
    (hl : ∀ᵐ w ∂M, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g M ∧ Tendsto (fun n => ∫ w, f n w ∂M) atTop (𝓝 (∫ w, g w ∂M)) := by
  have hm n := (hi n).aestronglyMeasurable
  simp only [← Real.norm_eq_abs] at hd
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hl,
    hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hd hl⟩,
    tendsto_integral_of_dominated_convergence _ hm hb hd hl⟩

omit [Fintype ι] in
lemma pass (h : ∀ n, Law S (p n))
    {b c : Ω → ℝ} {d : W → ℝ} {e : J → ℝ}
    (ib : Integrable b S.P) (ic : Integrable c S.P) (id : Integrable d S.time)
    (ie : Integrable e S.marks)
    (hb : ∀ n, ∀ᵐ ω ∂S.P, |(p n).val (S.left ω)| ≤ b ω)
    (hc : ∀ n, ∀ᵐ ω ∂S.P, |(p n).val (S.right ω)| ≤ c ω)
    (hd : ∀ n, ∀ᵐ w ∂S.time, |(p n).dir (S.state w) (S.drift w)| ≤ d w)
    (he : ∀ n, ∀ᵐ z ∂S.marks, |(p n).rem (S.pre z) (S.jump z)| ≤ e z)
    (hl : ∀ᵐ ω ∂S.P, Tendsto (fun n => (p n).val (S.left ω)) atTop (𝓝 (F.val (S.left ω))))
    (hr : ∀ᵐ ω ∂S.P, Tendsto (fun n => (p n).val (S.right ω)) atTop (𝓝 (F.val (S.right ω))))
    (hs : ∀ᵐ w ∂S.time, Tendsto (fun n => (p n).dir (S.state w) (S.drift w))
      atTop (𝓝 (F.dir (S.state w) (S.drift w))))
    (hj : ∀ᵐ z ∂S.marks, Tendsto (fun n => (p n).rem (S.pre z) (S.jump z))
      atTop (𝓝 (F.rem (S.pre z) (S.jump z)))) :
    Law S F := by
  obtain ⟨hi,h₁⟩ := pass_integral (fun n => (h n).left) ib hb hl
  obtain ⟨hk,h₂⟩ := pass_integral (fun n => (h n).right) ic hc hr
  obtain ⟨hm,h₃⟩ := pass_integral (fun n => (h n).drift) id hd hs
  obtain ⟨hn,h₄⟩ := pass_integral (fun n => (h n).jumps) ie he hj
  exact ⟨hi,hk,hm,hn,tendsto_nhds_unique ((h₂.sub h₁).congr' (.of_forall fun n =>
    (h n).identity)) (h₃.add h₄)⟩

lemma limit (hv : Valid S) (h : ∀ n, Law S (p n)) (hb : ∀ n, Bound C (p n))
    (hl : Test.Converges p F) : Law S F := by
  let _ := hv.finite
  refine pass h (integrable_const C) (integrable_const C) (hv.driftInt.const_mul C)
    (hv.jumpInt.const_mul C) (fun n => hv.left.mono fun _ hw => (hb n).val _ hw)
    (fun n => hv.right.mono fun _ hw => (hb n).val _ hw)
    (fun n => hv.state.mono fun _ hw => (hb n).dir _ hw _) (fun n => ?_)
    (hv.left.mono fun _ hw => hl.value _ hw) (hv.right.mono fun _ hw => hl.value _ hw)
    (hv.state.mono fun _ hw => hl.deriv _ hw _) ?_
  · filter_upwards [hv.pre,hv.jump] with z hx hj
    exact (hb n).rem _ hx _ hj
  · filter_upwards [hv.pre,hv.jump] with z hx hj
    exact hl.remainder hx hj

end Law

theorem functional (hv : Valid S) (hexp : ∀ l, 0 ≤ l → Law S (expon l)) (h : Generated F) :
    Law S F := by
  induction h with
  | base hl => exact hexp _ hl
  | add _ _ ih ik => exact ih.add ik
  | scale c _ ih => exact ih.scale _
  | limit _ hb hl ih => exact .limit hv ih hb hl

end Sample
end StableHeat.Jet
