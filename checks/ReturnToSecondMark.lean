import checks.TerminalMassConditional

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

variable {E F : Set World}

lemma charge_at_pause (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0)
    (hT : 0 ≤ T) (ht : T ≤ t) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hF : MeasurableSet[flow a T] F)
    (he : ∀ᵐ w ∂base a, w ∈ E →
      w ∈ atPause a d u v f g T z ∧ b ≤ net (evolve a d v t w)) :
    3*z * ((base a).real (F ∩ E) * b) ≤
      8 * ∫ w in F, survivalValue a d u v f g T w ∂base a := by
  have hA := pause_read a d u v hf hg T z
  have hm := past_measure ha hd hv hT ht hb hA hF he
  have hi : Integrable (fun w => net (evolve a d v T w)) (base a) := (hv.mean ha hd hT).1.int
  have hh := surviving_product ha hd hu hv hf hg h hT
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 3*z)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (s := F ∩ atPause a d u v f g T z) hh.int.integrableOn
      (ae_restrict_of_ae hh.nn) (Eventually.of_forall inter_subset_left)) (by norm_num : (0:ℝ) ≤ 8))
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _).integrableOn (hh.int.const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem ((flow a).le _ _ (hF.inter hA)),
    ae_restrict_of_ae (hv.evolves ha hd)] with w hw ho
  exact pause_value hz (ho T) hw.2

lemma short_charge (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (hr : grid i ≤ Selection.distance s (y-x)) (hF : MeasurableSet[flow a 0] F)
    (he : ∀ᵐ w ∂base a, w ∈ E → w ∈ simultaneous H j a d x y s u v) :
    3*H.level i * ((base a).real (F ∩ E) * H.z) ≤
      8 * ∫ w in F, shortValue H a d x y i u v w ∂base a := by
  have hp := H.duration i
  have ht : H.pause i ≤ horizon j := by linarith only [hp.2,horizon_long hj]
  refine charge_at_pause ha hd hu hv (H.hl _ (grid_pos i) x) (H.hl _ (grid_pos i) y)
    (disjoint_lens (grid_pos i) (close_means_apart hr hs hc)) hp.1.le ht
    (H.level_pos i).le H.hz.le ((flow a).mono hp.1.le _ hF) ?_
  filter_upwards [he,short_necessary ha hd hu hv hs hc hj x y] with w hw hh h
  exact hh (hw h)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.charge_at_pause
#print axioms StableHeat.Cut.Concentration.short_charge

