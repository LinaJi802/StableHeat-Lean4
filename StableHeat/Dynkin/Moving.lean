import StableHeat.Dynkin.Transport

/-! Joint moving exponential identity on an arbitrary closed time strip.
The ordinary generator is the backward heat operator. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {f g d e : Surface} {X Y : Path Ω} {μ η : State} {u v : Density Ω}

def Identity (P : Measure Ω) (X Y : Path Ω) (u v : Density Ω) (a s t : ℝ) (f g j k : Surface) :=
  Increment P s t (source a f g j k u v)
    (meanObs P X Y f g t t - meanObs P X Y f g s s)

lemma dom_mean (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hst : s ≤ t) (B : ℝ) (n) :
    Integrable (dom a B X Y u v n s t) (clock P s t) ∧
    (∫ w, dom a B X Y u v n s t w ∂clock P s t) =
      ∫ w, (factor a B+B)*totals u v w + B*totals u v w ∂clock P s t := by
  have hi := totals_int_segment hx hy hs
  have hj := (sample_mass hx ha hs hst n).int
  have hk := (sample_mass hy ha hs hst n).int
  have hm : Integrable (sampled X Y n s t) (clock P s t) := hj.add hk
  have eq : (∫ w, sampled X Y n s t w ∂clock P s t) = ∫ w, totals u v w ∂clock P s t := by
    unfold sampled totals
    rw [integral_add hj hk,sample_same hx ha hs hst,sample_same hy ha hs hst,
      integral_add (hx.total_integrable hs) (hy.total_integrable hs)]
  refine ⟨(hi.const_mul _).add (hm.const_mul _),?_⟩
  unfold dom
  rw [integral_add (hi.const_mul _) (hm.const_mul _),integral_add (hi.const_mul _) (hi.const_mul _),
    integral_const_mul B,integral_const_mul B,eq]

lemma pass {A : Type*} [MeasurableSpace A] {M : Measure A}
    {x y : ℕ → A → ℝ} {f g : A → ℝ} {d : ℝ}
    (hi : ∀ n, Integrable (x n) M) (hj : ∀ n, Integrable (y n) M)
    (hg : Integrable g M)
    (hx : ∀ᵐ w ∂M, Tendsto (fun n => x n w) atTop (𝓝 (f w)))
    (hy : ∀ᵐ w ∂M, Tendsto (fun n => y n w) atTop (𝓝 (g w)))
    (hb : ∀ n, ∀ᵐ w ∂M, |x n w| ≤ y n w)
    (he : ∀ n, (∫ w, y n w ∂M) = ∫ w, g w ∂M)
    (hd : ∀ n, (∫ w, x n w ∂M) = d) :
    Integrable f M ∧ (∫ w, f w ∂M) = d := by
  have hf : Integrable f M := by
    refine hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hi n).aestronglyMeasurable) hx) ?_
    filter_upwards [hx,hy,ae_all_iff.mpr hb] with w h k e
    rw [Real.norm_eq_abs]
    exact le_of_tendsto_of_tendsto' h.abs k e
  refine ⟨hf,?_⟩
  exact tendsto_nhds_unique (moving_limit hi hj hf hg hx hy hb he)
    (tendsto_const_nhds.congr' (.of_forall fun n => (hd n).symm))

theorem moving (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Curve T f d) (hg : Curve T g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Identity P X Y u v a s t f g (heatOp f d) (heatOp g e) := by
  obtain ⟨B,h₁⟩ := row hf
  obtain ⟨C,h₂⟩ := row hg
  let K := max B C
  have hp := h₁.mono (le_max_left _ C)
  have hq := h₂.mono (le_max_right B _)
  have hi := mesh_increment hx hy ha hp hq hs hst ht
  have hj := dom_mean hx hy ha hs hst K
  have hk := totals_int_segment hx hy hs
  have hh := pass (fun n => (hi n).int) (fun n => (hj n).1)
    ((hk.const_mul (factor a K+K)).add (hk.const_mul K))
    (cell_limit hx hy (zero_lt_one.trans ha.1) hp hq hs ht)
    (dom_limit hx hy a K hs)
    (cell_dom hx hy (zero_lt_one.trans ha.1) hp hq hs ht)
    (fun n => (hj n).2) (fun n => (hi n).value)
  exact ⟨hh.1,hh.2⟩

end StableHeat.SPDE.Dynkin
