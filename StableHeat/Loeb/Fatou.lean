import StableHeat.Loeb.Real
import StableHeat.Bands.Budget

/-! Transfer of one-sided integral bounds without assuming uniform integrability. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


lemma mabs (hm : ∀ n, Measurable (X n)) : ∀ n, Measurable (fun ω => |X n ω|) :=
  fun n => continuous_abs.measurable.comp (hm n)

def cap (c r : ℝ) := min (max r 0) c

lemma cap_nn (hc : 0 ≤ C) (r) : 0 ≤ cap C r := le_min (le_max_right _ _) hc
lemma cap_le (hc : 0 ≤ C) (r) : |cap C r| ≤ C := by
  rw [abs_of_nonneg (cap_nn hc _)]
  exact min_le_right _ _
lemma cap_small {r} (hr : 0 ≤ r) (C) : cap C r ≤ r :=
  (min_le_left _ _).trans_eq (max_eq_left hr)
lemma cont_cap (C : ℝ) : Continuous (cap C) := by unfold cap; fun_prop

lemma Tracks.nonneg_ae (h : Tracks P X x) (hm : ∀ n, Measurable (X n))
    (hn : ∀ᶠ n in L, 0 ≤ᵐ[P] X n) : 0 ≤ᵐ[law P] x := by
  have hu := ae_event (P := P) (A := fun n => {ω | 0 ≤ X n ω})
    (fun n => measurableSet_le measurable_const (hm n)) hn
  filter_upwards [h,hu] with w hw he
  exact ge_of_tendsto hw he

lemma Tracks.fatou (h : Tracks P X x) (hm : ∀ n, Measurable (X n)) (hx : Measurable x)
    (hb : ∀ᶠ n in L, Budget P (X n) C) : Budget (law P) x C := by
  have hn := h.nonneg_ae hm (hb.mono fun _ h => h.nn)
  have hu (k : ℕ) := (cont_cap k).measurable.comp hx
  have hi (k : ℕ) : Integrable (fun w => cap k (x w)) (law P) :=
    Integrable.of_bound (hu k).aestronglyMeasurable k
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact cap_le (Nat.cast_nonneg k) _)
  suffices hr : Integrable x (law P) ∧ (∫ w, x w ∂law P) ≤ C from ⟨hn,hr.1,hr.2⟩
  refine StableHeat.fatou_bound hi (fun k => ae_of_all _ fun _ =>
    cap_nn (Nat.cast_nonneg k) _) ?_ ?_
  · filter_upwards [hn] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x w))] with k hk
    change 0 ≤ x w at hw
    exact (show cap k (x w) = x w by rw [cap,max_eq_left hw,min_eq_left hk]).symm
  intro k
  refine le_of_tendsto ((h.map (cont_cap k)).expect (fun n => (cont_cap k).measurable.comp
    (hm n)) (hu k) (fun _ _ => cap_le (Nat.cast_nonneg k) _)) ?_
  filter_upwards [hb] with n hn
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => cap_nn (Nat.cast_nonneg k) _) hn.int
    (hn.nn.mono fun _ hr => cap_small hr _)).trans hn.le

lemma Tracks.integrable (h : Tracks P X x) (hm : ∀ n, Measurable (X n)) (hx : Measurable x)
    (hi : ∀ n, Integrable (X n) P) (hb : ∀ n, (∫ ω, |X n ω| ∂P) ≤ C) :
    Integrable x (law P) ∧ (∫ w, |x w| ∂law P) ≤ C := by
  have hh := h.abs.fatou (mabs hm) (continuous_abs.measurable.comp hx)
    (C := C) (Eventually.of_forall fun n => ⟨ae_of_all _ fun _ => abs_nonneg _,(hi n).abs,hb n⟩)
  exact ⟨hh.int.mono' hx.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le),hh.le⟩

lemma tracks_budget (hm : ∀ n, Measurable (X n)) (hb : ∀ n, Budget P (X n) C) :
    Tracks P X (st X) ∧ Budget (law P) (st X) C := by
  have hh : Tracks P X (st X) := tracks_st hm (C := C) (fun n => (hb n).int) (by
    intro n
    rw [integral_congr_ae ((hb n).nn.mono fun _ hr => abs_of_nonneg hr)]
    exact (hb n).le)
  exact ⟨hh,hh.fatou hm (mst hm) (Eventually.of_forall hb)⟩

end StableHeat.Loeb
