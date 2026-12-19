import StableHeat.Geometric.Variables

/-! Integral bound along a single backward heat characteristic, with
arbitrary terminal time and centre. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal

lemma exhaust {R : ℝ} {B : ℝ≥0∞} {f : ℝ → ℝ≥0∞} (hR : 0 < R)
    (h : ∀ t ≥ 0, t < R → (∫⁻ s in Ioc 0 t, f s) ≤ B) :
    (∫⁻ s in Ioc 0 R, f s) ≤ B := by
  let t n := max 0 (R - mesh n)
  have ht n : t n < R := max_lt hR (sub_lt_self _ (mesh_pos n))
  have he : Ioo (0:ℝ) R = ⋃ n, Ioc 0 (t n) := by
    ext s
    rw [mem_iUnion]
    constructor
    · intro hs
      obtain ⟨n,hn⟩ := ((mesh_limit.mono_right nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (sub_pos.mpr hs.2))).exists
      exact ⟨n,hs.1,(le_sub_comm.mpr hn.le).trans (le_max_right _ _)⟩
    · rintro ⟨n,hn⟩
      exact ⟨hn.1,hn.2.trans_lt (ht n)⟩
  have hd : Directed (· ⊆ ·) (fun n => Ioc 0 (t n)) := by
    intro i j
    rcases le_total (t i) (t j) with hh|hh
    · exact ⟨j,Ioc_subset_Ioc_right hh,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,Ioc_subset_Ioc_right hh⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,he,setLIntegral_iUnion_of_directed f hd]
  exact iSup_le fun n => h _ (le_max_left _ _) (ht n)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {a t R : ℝ} {N : Poisson.Noise a P ℱ}
  {u v : Density Ω} {X Y : Path Ω} {μ : State} {f g : Surface}

def average (P : Measure Ω) (E : Ground a) (u v : Density Ω) (x s h : ℝ) :=
  ∫⁻ ω, physical E h x (u s ω) (v s ω) ∂P

omit [IsProbabilityMeasure P] in
lemma malong (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (h : Inputs a f g) (T) : Measurable (along a T f g u v) := by
  have hf (k : Surface) (hk : Field k) :
      Measurable (Function.uncurry fun p : Ito.Point Ω => k (T-p.1.2)) :=
    hk.meas.comp ((measurable_const.sub
      ((measurable_snd.comp measurable_fst).comp measurable_fst)).prodMk measurable_snd)
  have he {w : Density Ω} (hw : Predictable ℱ w) :
      Measurable (Function.uncurry fun p : Ito.Point Ω => w p.1.2 p.1.1) :=
    (Dynkin.uncurried hw).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact mtoll _ (hf f h.fst.base) (hf g h.snd.base) (he hu) (he hv) measurable_snd

lemma cut_ray (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (ht : 0 ≤ t) (hR : t < R) (x) :
    (∫⁻ s in Ioc 0 t, average P E u v x s (R-s)) ≤
      ENNReal.ofReal (2*eval μ (kernel (Lambda a+1/2) R x (G E))) := by
  let f := offset (R-t) x (V a)
  let g := offset (R-t) x (U E)
  have h : Inputs a f g := inputs ha E (sub_pos.mpr hR) x
  let L := along a t f g u v
  obtain ⟨hi,hb⟩ := common hx hy ha h ht
  have h₀ : g t = kernel (Lambda a+1/2) R x (G E) := by
    funext y
    simp only [g,offset,max_eq_left ht,add_sub_cancel,kernel,U]
  have hm : Measurable (fun z => ENNReal.ofReal (2*L z)) :=
    (measurable_const.mul (malong hx.predictable hy.predictable h t)).ennreal_ofReal
  have hh : (∫⁻ z, ENNReal.ofReal (2*L z) ∂Ito.marks P a 0 t) ≤
      ENNReal.ofReal (2*eval μ (g t)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul 2)
      (ae_of_all _ fun _ => mul_nonneg (by norm_num) (toll_nn _ _ _ _ _ _)),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [h₀,Ito.marks,lintegral_prod _ hm.aemeasurable,clock,
    lintegral_prod_symm _ hm.lintegral_prod_right'.aemeasurable] at hh
  refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc ?_)) hh
  intro s hs
  have hd := sub_nonneg.mpr hs.2
  have he e φ : offset (R-t) x (shape e φ) (t-s) = kernel e (R-s) x φ := by
    funext y
    rw [offset,max_eq_left hd,show t-s+(R-t) = R-s by ring,kernel]
  simp only [average,physical,rate,spatial,L,along,f,g,V,U,he]

theorem ray (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hR : 0 < R) (x) :
    (∫⁻ s in Ioc 0 R, average P E u v x s (R-s)) ≤
      ENNReal.ofReal (2*eval μ (kernel (Lambda a+1/2) R x (G E))) :=
  exhaust hR (fun _ ht ht' => cut_ray hx hy ha E ht ht' x)

end StableHeat.Geometric
