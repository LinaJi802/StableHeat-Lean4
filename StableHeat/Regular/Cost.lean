import StableHeat.Regular.Budget

/-! Reduction of mark costs to deterministic heat integrals. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

open Function SPDE.Dynkin
variable {H : World → Mark → ℝ} {C B : ℝ}

lemma size_eq (ha : 0 < a) (hd : 0 ≤ d) (μ ω) (p : Mark) (hp : 0 < p.2.2) :
    size a d μ ω p = J a d (density a d μ p.1 ω p.2.1) p.2.2 := by
  unfold size bill pay density
  by_cases h : limit a d μ ω p.1 p.2.1 = ∞
  · rw [h,jump,ENNReal.top_rpow_of_pos (one_div_pos.mpr ha),
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hp).ne']
    have he : ∞ - ENNReal.ofReal d = ∞ := by
      by_contra hn
      exact ENNReal.add_ne_top.mpr ⟨hn,ENNReal.ofReal_ne_top⟩
        (tsub_add_cancel_of_le le_top)
    rw [he,ENNReal.toReal_top,J,root,Real.zero_rpow (one_div_pos.mpr ha).ne',zero_mul,
      zero_sub,max_eq_right (neg_nonpos.mpr hd)]
  · rw [jump_real ha hd hp.le h,ENNReal.toReal_ofReal (J_nn _ _ _ _)]

lemma estimated (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hm : Measurable (uncurry H)) (hn : ∀ ω p, 0 ≤ H ω p)
    (hs : 0 ≤ s) (ht : ∀ ω p, p.1 ∉ Ioc s t → H ω p = 0)
    (hi : Budget (volume.restrict (Ioc s t)) g C)
    (hw : ∀ r ∈ Ioc s t, ∀ x, 0 ≤ F r x)
    (he : ∀ r ∈ Ioc s t, Budget volume (fun x => F r x * M r x μ) (g r))
    (hb : ∀ r ∈ Ioc s t, ∀ x ω, Budget (nu a) (fun z => H ω (r,x,z))
      (F r x * density a d μ r ω x)) :
    Budget ((base a).prod (intensity a)) (uncurry H) C :=
  schedule hm hn hs ht hi he (G := fun r x ω => F r x * density a d μ r ω x)
    (fun r hr x => (density_budget ha hd μ (hs.trans_lt hr.1) x).scale (hw r hr x)) hb

lemma uniform (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hm : Measurable (uncurry H)) (hn : ∀ ω p, 0 ≤ H ω p)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : ∀ ω p, p.1 ∉ Ioc s t → H ω p = 0) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Ioc s t, ∀ x ω, Budget (nu a) (fun z => H ω (r,x,z))
      (B * density a d μ r ω x)) :
    Budget ((base a).prod (intensity a)) (uncurry H) ((t-s)*(B*mass μ)) := by
  have hi := Budget.constant (volume.restrict (Ioc s t)) (mul_nonneg hB (mass_nn μ))
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,volume_real_Ioc_of_le hst] at hi
  refine estimated ha hd μ hm hn hs ht hi (F := fun _ _ => B) (fun _ _ _ => hB)
    (fun r hr => ?_) hb
  obtain ⟨hf,he⟩ := Physical.state_slice (hs.trans_lt hr.1) μ
  exact Budget.scale ⟨ae_of_all _ hf.nn,hf.int,he.le⟩ hB

lemma msized (a d μ) : Measurable (uncurry (size a d μ)) :=
  (mbill a d μ measurable_fst measurable_snd).ennreal_toReal

lemma mreward (a d μ s t) (hm : Measurable (uncurry F)) :
    Measurable (uncurry (reward a d μ s t F)) :=
  Measurable.ite (measurable_snd.fst measurableSet_Ioc)
    ((msized a d μ).mul (hm.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)))
    measurable_const

lemma reward_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hm : Measurable (uncurry F)) (hB : ∀ r x, |F r x| ≤ B) :
    Integrable (uncurry (reward a d μ s t F)) ((base a).prod (intensity a)) := by
  have hk := kill_pos ha hd
  have hu := (abs_nonneg _).trans (hB 0 0)
  have hi := uniform (H := fun ω p => |reward a d μ s t F ω p|) ha hd μ
    (continuous_abs.measurable.comp (mreward a d μ s t hm)) (fun _ _ => abs_nonneg _) hs hst
    (fun ω p hp => by simp [reward,hp]) (mul_nonneg hu hk.le)
  refine Integrable.mono' (hi ?_).int (mreward a d μ s t hm).aestronglyMeasurable
    (ae_of_all _ fun _ => Real.norm_eq_abs _ |>.le)
  intro r hr x ω
  have hv := density_nn a d μ r ω x
  obtain ⟨hj,he⟩ := mean_real ha hd hv
  have hh : Budget (nu a) (J a d (density a d μ r ω x)) (kill a d * density a d μ r ω x) :=
    ⟨ae_of_all _ (J_nn _ _ _),hj,he.le⟩
  refine ((hh.scale (abs_nonneg (F r x))).bigger ?_).transfer ?_
  · rw [← mul_assoc]; gcongr; exact hB r x
  · filter_upwards [ae_pos a] with z hz
    simp only [reward,ite_eq_left hr,abs_mul,abs_of_nonneg (J_nn _ _ _ _),
      size_eq (zero_lt_one.trans ha.1) hd.le μ ω (r,x,z) hz,mul_comm]

end StableHeat.Cut
