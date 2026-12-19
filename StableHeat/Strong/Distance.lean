import StableHeat.Loeb.Pointwise
import StableHeat.Approx.Series

/-! L¹ distance and strong tracking on a fixed auxiliary measure space. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
open Function
variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → E → ℝ} {x y : Sample Ω → E → ℝ} {C ε : ℝ}


variable {f g h : E → ℝ}

def delta (ν : Measure E) (f g : E → ℝ) := ∫ z, |f z - g z| ∂ν
lemma delta_nn (ν : Measure E) (f g) : 0 ≤ delta ν f g := integral_nonneg fun _ => abs_nonneg _
lemma delta_symm (ν : Measure E) (f g) : delta ν f g = delta ν g f :=
  integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
@[simp] lemma delta_self (ν : Measure E) (f) : delta ν f f = 0 := by simp [delta]

lemma dev_delta (hf : Integrable f ν) (hg : Integrable g ν) :
    dev ν f g = ENNReal.ofReal (delta ν f g) := by
  unfold dev delta
  simp only [Real.eNorm_eq_ofReal_abs]
  exact (ofReal_integral_eq_lintegral_ofReal (hf.sub hg).abs
    (ae_of_all _ fun _ => abs_nonneg _)).symm

lemma delta_tri (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    delta ν f h ≤ delta ν f g + delta ν g h := by
  unfold delta
  refine le_trans ?_ (integral_add (hf.sub hg).abs (hg.sub hh).abs).le
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    fun z => abs_sub_le _ _ _

lemma delta_add {k : E → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hh : Integrable h ν) (hk : Integrable k ν) :
    delta ν (f+h) (g+k) ≤ delta ν f g + delta ν h k := by
  unfold delta
  refine le_trans ?_ (integral_add (hf.sub hg).abs (hh.sub hk).abs).le
  refine integral_mono ((hf.add hh).sub (hg.add hk)).abs
    ((hf.sub hg).abs.add (hh.sub hk).abs) fun z => ?_
  dsimp only [Pi.add_apply,Pi.sub_apply]
  rw [add_sub_add_comm]
  exact abs_add_le _ _

lemma delta_integral (hf : Integrable f ν) (hg : Integrable g ν) :
    |(∫ z, f z ∂ν) - ∫ z, g z ∂ν| ≤ delta ν f g := by
  rw [← integral_sub hf hg]; exact abs_integral_le_integral_abs

lemma mdelta {S : Type*} [MeasurableSpace S] [SFinite ν] {F G : S → E → ℝ}
    (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G)) :
    Measurable (fun s => delta ν (F s) (G s)) :=
  (continuous_abs.measurable.comp (hf.sub hg)).stronglyMeasurable.integral_prod_right'.measurable

structure Strong (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E)
    (X : ℕ → Ω → E → ℝ) (x : Sample Ω → E → ℝ) : Prop where
  meas : ∀ n, Measurable (uncurry (X n))
  limit_meas : Measurable (uncurry x)
  int : ∀ n, ∀ᵐ ω ∂P, Integrable (X n ω) ν
  limit_int : ∀ᵐ w ∂law P, Integrable (x w) ν
  tends : ∀ᵐ w ∂law P, Tendsto (fun n => delta ν (X n (w.get n)) (x w)) L (𝓝 0)

namespace Strong

lemma fibres (h : Strong P ν X x) :
    ∀ᵐ w ∂law P, ∀ᶠ n in L, Integrable (X n (w.get n)) ν := Loeb.points h.int

lemma add (H : Strong P ν X x) (G : Strong P ν Y y) :
    Strong P ν (fun n ω => X n ω + Y n ω) (fun w => x w + y w) := by
  refine ⟨fun n => (H.meas n).add (G.meas n),H.limit_meas.add G.limit_meas,
    fun n => ((H.int n).and (G.int n)).mono fun _ h => h.1.add h.2,
    (H.limit_int.and G.limit_int).mono fun _ h => h.1.add h.2,?_⟩
  filter_upwards [H.fibres,G.fibres,H.limit_int,G.limit_int,H.tends,G.tends] with w hi hj hx hy he hh
  have ht := he.add hh
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => delta_nn _ _ _) ?_
  exact (hi.and hj).mono fun _ h => delta_add h.1 hx h.2 hy

lemma integral (H : Strong P ν X x) :
    Tracks P (fun n ω => ∫ z, X n ω z ∂ν) (fun w => ∫ z, x w z ∂ν) := by
  filter_upwards [H.fibres,H.limit_int,H.tends] with w hi hx he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi,he.eventually (gt_mem_nhds hε)] with n hn hh
  rw [Real.dist_eq]
  exact (delta_integral hn hx).trans_lt hh

end Strong
end StableHeat.Loeb
