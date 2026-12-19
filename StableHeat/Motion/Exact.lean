import StableHeat.Motion.Picard
import StableHeat.Heat.Data

/-! Exact ground-potential propagator from arbitrary nonnegative bounded Borel data. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


lemma primitive {φ ψ : ℝ → ℝ} (hs : s ≤ b) (hb : b ≤ t)
    (hi : IntervalIntegrable ψ volume s t)
    (he : ∀ r ∈ Icc s t, φ r = C + ∫ z in s..r, ψ z) :
    AbsolutelyContinuousOnInterval φ b t ∧
    ∀ᵐ r ∂volume.restrict (Ioo b t), HasDerivAt φ (ψ r) r := by
  constructor
  · have hc : AbsolutelyContinuousOnInterval (fun _ => C) s t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have hp := hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
    apply (hp.mono (uIcc_subset_uIcc_right (mem_uIcc_of_le hs hb))).congr
    rw [uIcc_of_le hb]
    exact fun r hr => (he r ⟨hs.trans hr.1,hr.2⟩).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr hd
    have hd' := (hd (mem_uIcc_of_le (hs.trans hr.1.le) hr.2.le) s (by simp)).const_add C
    apply hd'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact he z ⟨hs.trans hz.1.le,hz.2.le⟩

namespace Linear

def run (s : ℝ) (f : ℝ → ℝ) (u : SpaceTime) (r : ℝ) := if s < r then u (r-s) else f

@[simp] lemma run_start (s f u) : run s f u s = f := by simp [run]

lemma transport (H : Clip (fun r => W (r+s)) (datum f) c)
    (_hu : Within (datum f) u) (he : Evolves (datum f) F u) (hb : Control F (datum f) (k c))
    (hr : r ∈ Icc s t) (x) :
    back (run s f u) t x r = datum f (t-s) x + ∫ z in s..r, back F (t-s) x (z-s) := by
  rw [intervalIntegral.integral_comp_sub_right,sub_self]
  rcases hr.1.eq_or_lt with e|e
  · subst r; simp [back,datum]
  · rw [back,run,ite_eq_left e,show t-r = t-s-(r-s) by ring]
    exact he.transport H.free hb (k_rate H.pos) (sub_pos.mpr e) (sub_le_sub_right hr.2 s) _

lemma start (hf : Data f) (H : Clip (fun r => W (r+s)) (datum f) c)
    (hm : Measurable (Function.uncurry W)) (hw : RateOn s T W) :
    ∃ u, Killed s T W u ∧ u s = f ∧ ∀ r ∈ Icc s T, ∀ x, 0 ≤ u r x := by
  let u := limit (fun r => W (r+s)) c (datum f)
  let F := fun r y => -(W (r+s) y * u r y)
  let v := run s f u
  have hu : Within (datum f) u := H.limit_within
  have hc : Control F (datum f) (k c) := H.control hu
  have he : Evolves (datum f) F u := H.solution
  have hbb (t) (ht : t ∈ Icc s T) : BB (v t) := by
    unfold v run
    split
    · exact hu.bb H.free (by linarith)
    · exact hf.toBB
  have hn (t) (ht : t ∈ Icc s T) (x) : 0 ≤ v t x := by
    unfold v run
    split
    · exact hu.nn _ (by linarith) _
    · exact hf.nn _
  obtain ⟨C,hC⟩ := hf.bound
  have hC' : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb (t) (ht : t ∈ Icc s T) (x) : |v t x| ≤ C := by
    rw [abs_of_nonneg (hn _ ht _)]
    unfold v run
    split
    · exact (hu.le _ (by linarith) _).trans ((le_abs_self _).trans (P_bound hC _ _))
    · exact (le_abs_self _).trans (hC _)
  have ht' {b t} (hs : s ≤ b) (hbt : b ≤ t) (x) :
      AbsolutelyContinuousOnInterval (back v t x) b t ∧
      ∀ᵐ r ∂volume.restrict (Ioo b t), HasDerivAt (back v t x) (back F (t-s) x (r-s)) r := by
    apply primitive hs hbt _ (fun r hr => transport H hu he hc hr _)
    rcases (hs.trans hbt).eq_or_lt with h|h
    · subst t; exact IntervalIntegrable.refl
    · simpa only [zero_add,sub_add_cancel] using!
        (hc.back_interval H.free (k_rate H.pos) (sub_pos.mpr h) x).comp_sub_right s
  refine ⟨v,⟨hbb,⟨C,hC',hb⟩,?_,fun hs hb _ x => (ht' hs hb x).1,?_⟩,run_start _ _ _,hn⟩
  · intro t ht
    obtain ⟨D,hD,hd⟩ := hw.bound
    refine ⟨((slice hm t).mul (hbb t ht).meas).neg,D*C,fun x => ?_⟩
    rw [abs_neg,abs_mul,abs_of_nonneg (hw.nn t ht x)]
    exact mul_le_mul (hd _ ht _) (hb _ ht _) (abs_nonneg _) hD
  · intro b t hs hbt ht x
    filter_upwards [(ht' hs hbt x).2,ae_restrict_mem measurableSet_Ioo] with r h hr
    apply h.congr_deriv
    simp only [back,F,sub_add_cancel,v,run,ite_eq_left (hs.trans_lt hr.1)]
    rw [show t-s-(r-s) = t-r by ring]

end Linear

lemma Frame.clip (Q : Frame a) (hf : Data f) (hs : 0 < s)
    (hm : Measurable (Function.uncurry (potential a))) :
    Linear.Clip (fun r => potential a (r+s)) (datum f) (StableHeat.W a 0/s) := by
  have hC := (div_pos (Q.W_pos 0) hs).le
  refine ⟨Free.of_function hf.toBB hf.nn,hC,?_,?_,?_⟩
  · have he : Function.uncurry (fun r => potential a (r+s)) = Function.uncurry (potential a) ∘
      (fun z : ℝ × ℝ => (z.1+s,z.2)) := rfl
    rw [he]
    exact hm.comp (by fun_prop)
  · intro t ht y
    unfold potential
    exact (div_pos (Q.W_pos (y/√(t+s))) (add_pos ht hs)).le
  · intro t ht y
    unfold potential k
    have he : s ≤ t+s := le_add_of_nonneg_left ht.le
    refine le_trans ?_ (le_mul_of_one_le_right hC (size_ge t))
    exact (div_le_div_of_nonneg_left (Q.W_pos (y/√(t+s))).le hs he).trans
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (Q.W_bd.bound _)) hs.le)

lemma Frame.solve (Q : Frame a) (hf : Data f) (hs : 0 < s) (T : ℝ) :
    ∃ u, Killed s T (potential a) u ∧ u s = f ∧ ∀ r ∈ Icc s T, ∀ x, 0 ≤ u r x := by
  have hm : Measurable (Function.uncurry (potential a)) := by
    have h := Q.W_bd.continuous.measurable
    unfold Function.uncurry potential
    fun_prop
  exact Linear.start hf (Q.clip hf hs hm) hm (Q.rate hs _)
end StableHeat.Mix
