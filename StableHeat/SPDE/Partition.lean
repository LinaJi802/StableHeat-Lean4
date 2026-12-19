import StableHeat.SPDE.Surface

/-! From time-independent tests to time-dependent tests by a telescoping identity. -/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Real Filter Topology Grid Poisson
variable {T s t v a : ℝ} {f d : Surface} {q : ℝ → State}

def change (q : ℝ → State) (v : ℝ) (f : Surface) (s t : ℝ) :=
  eval (q (min t v)) (f t) - eval (q (min s v)) (f s)

def approxI (q : ℝ → State) (v T : ℝ) (f d : Surface) (s t : ℝ) (n : ℕ) :=
  change q v f s t - block (temporal q v d) n T s t -
    1/2 * block (spatial q (Lap f)) n v s t

def movingI (q : ℝ → State) (v : ℝ) (f d : Surface) (s t : ℝ) :=
  change q v f s t - (∫ r in Ioc s t, eval (q (min r v)) (d r)) -
    1/2 * ∫ r in Ioc (min s v) (min t v), eval (q r) (Lap f r)

def movingQ (q : ℝ → State) (v : ℝ) (f : Surface) (s t : ℝ) :=
  ∫ r in Ioc (min s v) (min t v), eval (q r) (f r)

lemma Curve.telescopes (h : Curve T f d) (hc : Cad q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (v) (n) :
    approxI q v T f d s t (n+1) =
      approxI q v T f d s ((s+t)/2) n + approxI q v T f d ((s+t)/2) t n := by
  unfold approxI change
  rw [(h.time.temporal_good q v).split hs hst ht T n,
    (h.space.spatial_good hc).split hs hst ht v n]
  ring

lemma Curve.limitI (h : Curve T f d) (hc : Cad q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hv : 0 ≤ v) :
    Tendsto (approxI q v T f d s t) atTop (𝓝 (movingI q v f d s t)) :=
  ((tendsto_const_nhds (x := change q v f s t)).sub
    (h.time.temporal_limit hc hs hst ht hv)).sub
      ((h.space.spatial_limit hc hs hst ht v).const_mul _)

lemma Regular.grid_bound (h : Regular T f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ∈ Icc 0 T, ∀ y, |f r y| ≤ C) (hc : Cad q)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hv : 0 ≤ v) (k) :
    block (spatial q f) k v s t ≤ C * ∫ r in Ioc 0 v, mass (q r) := by
  have hi := hc.integrable mass_cont le_rfl v
  have hm : Ioc (min s v) (min t v) ⊆ Ioc 0 v :=
    Ioc_subset_Ioc (le_min hs hv) (min_le_right _ _)
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (hi.const_mul C)
    (ae_of_all _ fun r => mul_nonneg hC (mass_nn (q r))) (ae_of_all _ fun _ hr => hm hr))
  refine setIntegral_mono_on ((h.spatial_good hc).integrable hs hst ht v k)
    (IntegrableOn.mono_set (hi.const_mul C) hm) measurableSet_Ioc ?_
  intro r hr
  have h₁ := Icc_subset_Icc hs ht (cells k (stopped_subset hr)).1
  exact (le_abs_self _).trans (bound_eval _ (hb _ h₁))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ}

def path (X : Path Ω) (ω : Ω) (r : ℝ) := X r ω

theorem Segment.grid (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Curve T f d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (k : ℕ) :
    Exponential a P ℱ s t (fun ω => approxI (path X ω) (τ n ω) T f d s t k)
      (fun ω => block (spatial (path X ω) (power a f)) k (τ n ω) s t) := by
  let _ := N.complete
  induction k generalizing s t with
  | zero =>
    have h₀ : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
    apply (h.smooth_fixed ha hl he n (hf.smooth _ h₀) (hf.nonneg _ h₀) hs hst).congr
    · refine ae_of_all _ fun ω => ?_
      simp only [approxI,path,innovation,change,block,temporal,sample,cell,spatial,Lap,drift,
        min_eq_left ht,min_eq_left (hst.trans ht)]
      rw [← hf.evolve _ hs _ ⟨hst,ht⟩]
      ring
    · exact ae_of_all _ fun _ => rfl
  | succ k ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    apply ((ih (h.shrink h₂) (he.shrink h₂) hs h₁ (h₂.trans ht)).join (ih h he (hs.trans h₁) h₂ ht) h₁ h₂).congr
    · exact h.cadlag.mono fun ω hw => hf.telescopes (q := path X ω) hw hs hst ht _ _
    · exact h.cadlag.mono fun ω hw =>
        ((hf.pow (zero_lt_one.trans ha.1).le).spatial_good (q := path X ω) hw).split hs hst ht _ _

theorem Segment.moving (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Localization P ℱ X τ) (he : TestedUntil N X u τ t) (n : ℕ)
    (hf : Curve T f d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Exponential a P ℱ s t (fun ω => movingI (path X ω) (τ n ω) f d s t)
      (fun ω => movingQ (path X ω) (τ n ω) (power a f) s t) := by
  let _ := N.complete
  have hg := hf.pow (zero_lt_one.trans ha.1).le
  obtain ⟨C,hC,hb⟩ := hg.bound
  refine Exponential.limit (h.grid ha hl he n hf hs hst ht) (K := C*n) ?_ ?_ ?_
  · intro k
    filter_upwards [h.cadlag,hl.control n] with ω hw heq
    exact (hg.grid_bound (q := path X ω) hC hb hw hs hst ht (hl.bounds n ω).1 k).trans
      (mul_le_mul_of_nonneg_left heq hC)
  · exact h.cadlag.mono fun ω hw => hf.limitI (q := path X ω) hw hs hst ht (hl.bounds n ω).1
  · exact h.cadlag.mono fun ω hw => hg.spatial_limit (q := path X ω) hw hs hst ht _

end StableHeat.SPDE
