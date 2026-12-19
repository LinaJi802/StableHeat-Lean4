import StableHeat.Bands.Bounds
import StableHeat.Bands.Budget

/-! Heat averages at density times, and passage from marginal estimates
at deterministic times to the weighted time-space integral. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE Geometric Heat
variable {a h τ T b c d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def av (h x : ℝ) (f : ℝ → ℝ) := pair f (heatTest h x)
def A (h x : ℝ) (f g : ℝ → ℝ) := av h x f + av h x g
def D (h x : ℝ) (f g : ℝ → ℝ) := av h x f - av h x g
def Aₛ (u v : Density Ω) (h : ℝ) (w : Site Ω) := A h w.1 (localDensity u w) (localDensity v w)
def Dₛ (u v : Density Ω) (h : ℝ) (w : Site Ω) := D h w.1 (localDensity u w) (localDensity v w)
def area (θ : Measure ℝ) (τ T : ℝ) := θ.real univ * (volume.restrict (Ioc τ T)).real univ

lemma area_nn (θ τ T) : 0 ≤ area θ τ T := mul_nonneg measureReal_nonneg measureReal_nonneg
lemma av_nn (hh : 0 < h) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x) :
    0 ≤ av h x f := integral_nonneg (fun y => mul_nonneg (hf _) ((heatTest_data hh x).nn y))
lemma A_nn (hh : 0 < h) {f g : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) (x) :
    0 ≤ A h x f g := add_nonneg (av_nn hh hf _) (av_nn hh hg _)
omit m in
lemma Aₛ_nn (hh : 0 < h) (hu : ∀ s ω y, 0 ≤ u s ω y) (hv : ∀ s ω y, 0 ≤ v s ω y) (w) :
    0 ≤ Aₛ u v h w := A_nn hh (hu _ _) (hv _ _) _

variable {S : Type*} [MeasurableSpace S] {f : S → ℝ → ℝ} {x k : S → ℝ} {w : S → Site Ω}

lemma mav (hf : Measurable (Function.uncurry f)) (hx : Measurable x) (hk : Measurable k) :
    Measurable (fun z => av (k z) (x z) (f z)) := by
  have he : Measurable (Function.uncurry fun z => heatTest (k z) (x z)) := by
    unfold Function.uncurry heatTest K
    fun_prop
  exact mpair hf he

lemma mav_site (hu : Predictable ℱ u) (hw : Measurable w) (hk : Measurable k) :
    Measurable (fun z => av (k z) (w z).1 (localDensity u (w z))) :=
  mav (mdensity hu hw.snd.fst hw.snd.snd) hw.fst hk

lemma mA (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hw : Measurable w) (hk : Measurable k) :
    Measurable (fun z => Aₛ u v (k z) (w z)) := (mav_site hu hw hk).add (mav_site hv hw hk)

lemma mD (hu : Predictable ℱ u) (hv : Predictable ℱ v) (hw : Measurable w) (hk : Measurable k) :
    Measurable (fun z => Dₛ u v (k z) (w z)) := (mav_site hu hw hk).sub (mav_site hv hw hk)

lemma time_slices (hx : Solution N μ X u) (hτ : 0 ≤ τ) (T : ℝ) :
    ∀ᵐ z ∂(volume.restrict (Ioc τ T)).prod P, Represents (X z.1 z.2) (u z.1 z.2) :=
  Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hx.slices hτ T)

lemma site_slices (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : Solution N μ X u) (hτ : 0 ≤ τ) (T : ℝ) :
    ∀ᵐ w ∂zone θ P τ T, Represents (X w.2.1 w.2.2) (localDensity u w) :=
  Measure.quasiMeasurePreserving_snd.ae (time_slices hx hτ T)

omit m in
lemma A_eval {s : ℝ} {ω : Ω} (hx : Represents (X s ω) (u s ω))
    (hy : Represents (Y s ω) (v s ω)) (h x) :
    Aₛ u v h (x,s,ω) = amount X Y s h x ω := by
  simp only [Aₛ,A,av,localDensity,amount,heat,M,hx.eval,hy.eval]

lemma on_zone (θ : Measure ℝ) [IsFiniteMeasure θ] {f : Site Ω → ℝ} (hm : Measurable f)
    (hn : ∀ w, 0 ≤ f w) (hb : 0 ≤ b)
    (he : ∀ x, ∀ᵐ s ∂volume.restrict (Ioc τ T), Budget P (fun ω => f (x,s,ω)) b) :
    Budget (zone θ P τ T) f (area θ τ T * b) := by
  rw [zone,area,mul_assoc]
  refine Budget.uniform hm hn (mul_nonneg measureReal_nonneg hb) (ae_of_all _ fun y => ?_)
  exact Budget.uniform (hm.comp (show Measurable (fun z : ℝ × Ω => (y,z)) by fun_prop))
    (fun _ => hn _) hb (he y)

lemma on_states (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : Solution N μ X u) (hy : Solution N μ Y v) (hτ : 0 ≤ τ)
    {f : Site Ω → ℝ} {g : ℝ → ℝ → Ω → ℝ} (hm : Measurable f)
    (hn : ∀ w, 0 ≤ f w) (hb : 0 ≤ b)
    (he : ∀ s ≥ τ, ∀ x, Budget P (g s x) b)
    (hk : ∀ s ω, Represents (X s ω) (u s ω) → Represents (Y s ω) (v s ω) →
      ∀ x, g s x ω = f (x,s,ω)) : Budget (zone θ P τ T) f (area θ τ T*b) := by
  apply on_zone θ hm hn hb
  intro y
  filter_upwards [Measure.ae_ae_of_ae_prod (time_slices hx hτ T),
    Measure.ae_ae_of_ae_prod (time_slices hy hτ T),ae_restrict_mem measurableSet_Ioc] with s hs ht hr
  exact (he s hr.1.le y).transfer ((hs.and ht).mono fun ω hw => hk s ω hw.1 hw.2 _)

end StableHeat.Bands
