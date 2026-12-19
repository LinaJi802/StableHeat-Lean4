import StableHeat.Bridge.Root

/-! From individual marks to pathwise modular estimates on space-time strips. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


lemma mark_budget {H : Mark → ℝ} (hm : Measurable H) (hs : 0 ≤ s)
    (ht : ∀ p, p.1 ∉ Ioc s t → H p = 0) (hu : Measurable U) (hb : Budget (strip t) U C)
    (he : ∀ r ∈ Ioc s t, ∀ x, Budget (nu a) (fun z => toll (H (r,x,z))) (U (r,x))) :
    Budget (intensity a) (fun p => toll (H p)) C := by
  have hm' : Measurable (fun p => toll (H p)) := toll_cont.measurable.comp hm
  apply Budget.of_cap hm' (ae_of_all _ fun _ => toll_nn _) hb.pos
  refine le_trans ?_ hb.cap
  unfold intensity strip spanTime
  rw [lintegral_prod _ hm'.ennreal_ofReal.aemeasurable,lintegral_prod _ hu.ennreal_ofReal.aemeasurable,
    ← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) t ⊆ Ioi 0 from fun _ h => h.1),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun r => ?_
  have hz : Measurable (fun q : ℝ × ℝ => toll (H (r,q))) :=
    hm'.comp (measurable_const.prodMk measurable_id')
  rw [lintegral_prod _ hz.ennreal_ofReal.aemeasurable]
  by_cases hr : r ∈ Ioc s t
  · rw [indicator_of_mem (show r ∈ Ioc 0 t from ⟨hs.trans_lt hr.1,hr.2⟩)]
    exact lintegral_mono fun x => (he r hr x).cap
  · have hzero (x z) : H (r,x,z) = 0 := ht _ hr
    simp only [hzero,toll,abs_zero,κ_zero,ENNReal.ofReal_zero,lintegral_zero,zero_le]

def shape (a s t : ℝ) (f : ℝ → ℝ) (U : ℝ × ℝ → ℝ) (p : Mark) :=
  if p.1 ∈ Ioc s t then f p.2.1 * root a (U (p.1,p.2.1)) * p.2.2 else 0

lemma shape_meas (a s t) (hf : Measurable f) (hu : Measurable U) :
    Measurable (shape a s t f U) := by
  unfold shape root
  exact Measurable.ite (measurable_fst measurableSet_Ioc)
    (((hf.comp measurable_snd.fst).mul ((hu.comp (measurable_fst.prodMk measurable_snd.fst)).pow
      measurable_const)).mul measurable_snd.snd) measurable_const

lemma shape_gap (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hf : Measurable f) (hc : ∀ x, |f x| ≤ C)
    (hu : Measurable U) (hn : ∀ z, 0 ≤ U z) (hi : Integrable U (strip t))
    (hv : Measurable V) (hp : ∀ z, 0 ≤ V z) (hj : Integrable V (strip t)) :
    Budget (intensity a) (fun p => toll (shape a s t f U p - shape a s t f V p))
      (C^a * Loeb.delta (strip t) U V) := by
  have hb : Budget (strip t) (fun z => |U z - V z|) (Loeb.delta (strip t) U V) :=
    ⟨ae_of_all _ fun _ => abs_nonneg _,(hi.sub hj).abs,le_rfl⟩
  refine mark_budget ((shape_meas a s t hf hu).sub (shape_meas a s t hf hv)) hs
    (fun p he => by simp [shape,he]) (measurable_const.mul
      (continuous_abs.measurable.comp (hu.sub hv))) (hb.scale (rpow_nonneg
        ((abs_nonneg _).trans (hc 0)) a)) ?_
  intro r hr x
  simp only [shape,ite_eq_left hr]
  exact toll_roots ha (hn _) (hp _) (hc x)

lemma shape_bound (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hf : Measurable f) (hc : ∀ x, |f x| ≤ C)
    (hu : Measurable U) (hn : ∀ z, 0 ≤ U z) (hi : Integrable U (strip t)) :
    Budget (intensity a) (fun p => toll (shape a s t f U p)) (C^a * ∫ z, U z ∂strip t) := by
  have hh := shape_gap ha hs hf hc hu hn hi (V := fun _ => 0)
    measurable_const (fun _ => le_rfl) (integrable_zero _ _ _)
  have hzero : shape a s t f (fun _ => 0) = fun _ => 0 := by
    ext p
    simp [shape,root,zero_rpow (inv_pos.mpr (zero_lt_one.trans ha.1)).ne']
  simpa only [hzero,sub_zero,Loeb.delta,abs_of_nonneg (hn _)] using hh

end StableHeat.Joint

