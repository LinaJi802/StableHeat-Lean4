import StableHeat.Regular.Segment

/-! Summing the segment equations across births, including any jump at the terminal time. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

def reward (a d : ℝ) (μ : State) (s t : ℝ) (F : ℝ → ℝ → ℝ) (ω : World) (p : Mark) :=
  if p.1 ∈ Ioc s t then size a d μ ω p * F p.1 p.2.1 else 0

lemma Moving.born (hm : Moving t F G) (a d μ ω) (hst : s ≤ t) (hp : p.1 ≤ t) :
    Line a d s t F G (source a d μ ω p) (reward a d μ s t F ω p) := by
  let w := size a d μ ω p
  let X := fun r => beam a d (atom p.2.1) w (r-p.1)
  have hw : 0 ≤ w := size_nn _ _ _ _ _
  by_cases he : p.1 ≤ s
  · rw [reward,ite_eq_right (fun h => h.1.not_ge he)]
    refine (hm.segment a d (atom p.2.1) hw he hst).congr hst fun r hr => ?_
    exact (ite_eq_left (he.trans hr.1)).symm
  have hs := lt_of_not_ge he
  have hi : Line a d p.1 t F G X 0 := hm.segment _ _ _ hw le_rfl hp
  have hq : slope a d F G (source a d μ ω p) = (Ici p.1).indicator (slope a d F G X) := by
    funext r
    by_cases hr : p.1 ≤ r
    · rw [indicator_of_mem (show r ∈ Ici p.1 from hr),slope,slope,source,ite_eq_left hr]
    · simp [slope,source,hr]
  have hr : (volume.restrict (Ioc s t)).restrict (Ici p.1) =
      volume.restrict (Ioc p.1 t) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioc_inter_Ioi,max_eq_right hs.le]
  have ha : eval (X p.1) (F p.1) = w * F p.1 p.2.1 := by
    simp [X,beam_eval hw _ _ _ (show (0:ℝ) ≤ 0 from le_rfl) (hm.bb p.1)]
  constructor
  · rw [hq,IntegrableOn,integrable_indicator_iff measurableSet_Ici,IntegrableOn,hr]
    exact hi.int
  · rw [hq,integral_indicator measurableSet_Ici,hr,reward,
      ite_eq_left (show p.1 ∈ Ioc s t from ⟨hs,hp⟩),
      show source a d μ ω p s = 0 from ite_eq_right he,eval_zero_state,sub_zero,
      show source a d μ ω p t = X t from ite_eq_left hp,← ha]
    linarith only [hi.inc]

lemma Good.line (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (hm : Moving t F G) (hs : 0 ≤ s) (hst : s ≤ t) :
    Line a d s t F G (fun r => state a d μ r ω)
      (∑ p ∈ h.points t, reward a d μ s t F ω p) := by
  have hi := hm.segment a d μ zero_le_one hs hst
  have hj := Line.sum (S := h.points t) (u := reward a d μ s t F ω)
    (q := source a d μ ω) hm fun p hp => hm.born _ _ _ _ hst (h.supported hp).2
  have hu := hi.add hj hm
  rw [zero_add] at hu
  apply hu.congr hst
  intro r hr
  rw [sub_zero]
  exact (h.expansion ha hd hr.2).symm

lemma Good.reward_sum (h : Good a d μ ω) (hs : 0 ≤ s) (F)
    (hi : Integrable (reward a d μ s t F ω) (N ω)) :
    (∫ p, reward a d μ s t F ω p ∂N ω) = ∑ p ∈ h.points t, reward a d μ s t F ω p := by
  have he : ∀ᵐ p ∂N ω, p ∉ h.points t → reward a d μ s t F ω p = 0 := by
    filter_upwards [h.marks] with p hp
    intro hn
    by_cases ht : p.1 ∈ Ioc s t
    · have hb : bill a d μ ω p = 0 := not_ne_iff.mp fun hb =>
        hn (h.mem.mpr ⟨⟨⟨hs.trans_lt ht.1,ht.2⟩,pos_iff_ne_zero.mpr hb⟩,hp.2.1.1⟩)
      simp [reward,size,hb]
    · exact ite_eq_right ht
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := (h.points t : Set Mark)) he,
    setIntegral_finset _ hi.integrableOn]
  apply Finset.sum_congr rfl
  intro p hp
  simp [measureReal_def,(h.mem.mp hp).2]

end StableHeat.Cut
