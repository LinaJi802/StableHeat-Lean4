import StableHeat.Dynkin.Temporal

/-! Identification of the limit of the spatial and temporal sums. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {f g d e : Surface} {X Y : Path Ω} {μ η : State} {u v : Density Ω}

def source (a : ℝ) (f g d e : Surface) (u v : Density Ω) (w : Ω × ℝ) :=
  force a (f w.2) (g w.2) (d w.2) (e w.2) (u w.2 w.1) (v w.2 w.1)

lemma cell_limit (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : 0 < a) (hf : Row T B f d) (hg : Row T B g e)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    ∀ᵐ w ∂clock P s t, Tendsto
      (fun n => inspect (bothCell a f g d e X Y u v) n s t w) atTop
      (𝓝 (source a f g (heatOp f d) (heatOp g e) u v w)) := by
  filter_upwards [clock_event hx.cadlag s t,clock_event hy.cadlag s t,clock_time P s t,
    hx.slices hs,hy.slices hs] with w hc hc' hw hu hv
  have H := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw)
  have hi n := Icc_subset_Icc hs ht (cells n hw).1
  have hl := (converges hw).1.mono_right nhdsWithin_le_nhds
  have hh := hf.approx (z := fun n => (cell n s t w.2).1) H hi hl
  have hh' := hg.approx (z := fun n => (cell n s t w.2).1) H hi hl
  have h₁ := force_limit ha hh.1 hh'.1 hh.2 hh'.2 hu.slice hv.slice
  have h₂ := secant_limit (q := fun r => X r w.1) (p := fun r => Y r w.1)
    hf.toCurve hg.toCurve hc hc' hs ht hw
  have h₃ := (eval_continuous (hf.time.space _ H) (hf.second _ H).norm).tendsto _ |>.comp
    (right_state (q := fun r => X r w.1) hc hw hs)
  have h₄ := (eval_continuous (hg.time.space _ H) (hg.second _ H).norm).tendsto _ |>.comp
    (right_state (q := fun r => Y r w.1) hc' hw hs)
  suffices he : source a f g (heatOp f d) (heatOp g e) u v w =
      force a (f w.2) (g w.2) (halfLap (f w.2)) (halfLap (g w.2)) (u w.2 w.1) (v w.2 w.1) -
      obs (f w.2) (g w.2) (X w.2 w.1) (Y w.2 w.1) *
        (eval (X w.2 w.1) (d w.2) + eval (Y w.2 w.1) (e w.2)) by
    rw [he]
    exact h₁.sub (h₂.mul (h₃.add h₄))
  simp only [force,weight,rate,obs,source,hu.eval,hv.eval,
    source_pair hf H hu.slice,source_pair hg H hv.slice]
  ring

def sampled (X Y : Path Ω) (n : ℕ) (s t : ℝ) (w : Ω × ℝ) :=
  inspect (sampledMass X) n s t w + inspect (sampledMass Y) n s t w

def dom (a B : ℝ) (X Y : Path Ω) (u v : Density Ω) (n : ℕ) (s t : ℝ) (w : Ω × ℝ) :=
  (factor a B+B)*totals u v w + B * sampled X Y n s t w

lemma cell_dom (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : 0 < a) (hf : Row T B f d) (hg : Row T B g e)
    (hs : 0 ≤ s) (ht : t ≤ T) (n) :
    ∀ᵐ w ∂clock P s t, |inspect (bothCell a f g d e X Y u v) n s t w| ≤
      dom a B X Y u v n s t w := by
  filter_upwards [clock_time P s t,hx.slices hs,hy.slices hs] with w hw hu hv
  have H := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw)
  have hi := Icc_subset_Icc hs ht (cells n hw).1
  have hj := Icc_subset_Icc hs ht (cells n hw).2
  refine (abs_sub _ _).trans (add_le_add ?_ (time_bound hf hg X Y hi hj (w := w) H))
  exact force_bound ha (hf.first _ hi) (hg.first _ hi) (hf.half _ hi)
    (hg.half _ hi) hu.slice hv.slice

lemma dom_limit (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (a B : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ w ∂clock P s t, Tendsto (fun n => dom a B X Y u v n s t w) atTop
      (𝓝 ((factor a B+B)*totals u v w + B * totals u v w)) := by
  filter_upwards [sample_converges hx hs,sample_converges hy hs] with w h k
  exact tendsto_const_nhds.add ((h.add k).const_mul B)

end StableHeat.SPDE.Dynkin
