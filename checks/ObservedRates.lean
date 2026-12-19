import checks.Observation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The rates used by the stopping argument belong to actual paths
and are the full Lévy integrals. Endpoints are removed by atomlessness. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀


lemma Live.controls (H : Live X Y u u' a z h b₀) (hw : Wide a h) (hs : scale a h ≤ h)
    (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ)))) :
    ∀ᵐ t ∂volume, t ∈ Ico 0 (S₀).E → ((S₀).P t).Controls (bracketConstant a) := by
  obtain ⟨δ,hδ,hd⟩ := H.separated_test (Z := Z) hw hz.1
  filter_upwards [H.onPath.zoom hw H.inRect.1] with τ hτ ht
  have he : τ ∈ Icc 0 (spanTime h b₀.1.1) :=
    ⟨ht.1,ht.2.le.trans (H.bounds (Z := Z) hw).2.2⟩
  let s := age h b₀.1.1 τ
  have hr : 0 < b₀.1.1+h-s := by
    have hh : s ≤ b₀.1.1 := (hw.actual H.inRect.1 he).1.2
    linarith only [hh,hw.step.1]
  have hx : testGap X Y a h b₀ τ =
      spread (infiniteTest a (b₀.1.1+h-s) b₀.1.2) (u s b₀.2) (u' s b₀.2) :=
    (hτ he).2 _
  have hb := H.small (Z := Z) hw hs hz.2 ht
  exact rates_control (hτ he).1 hw.alpha hw.power hr hx
    (hδ.trans_le (hd _ he).1) (by linarith only [hw.step.2,hb])

namespace LogSample
structure Regular (S : LogSample) (l : ℝ) : Prop where
  path : LogPath l S.E S.cost S.R
  like : IntegrableOn (fun s => (S.P s).like) (Ioc (l/2) S.E)
  gap : IntegrableOn (fun s => (S.P s).gap) (Ioc (l/2) S.E)
  likeVar : IntegrableOn (fun s => (S.P s).likeVar) (Ioc (l/2) S.E)
  gapVar : IntegrableOn (fun s => (S.P s).gapVar) (Ioc (l/2) S.E)

theorem Regular.restrict {S : LogSample} (hR : S.Regular l)
    (hc : ∀ᵐ t ∂volume, t ∈ Ico (0:ℝ) S.E → (S.P t).Controls C) :
    RatesOn l (S.stop l) C S.P := by
  have hu : S.stop l ≤ S.E := hR.path.gstops.1.2
  have hv : Ioc (l/2) (S.stop l) ⊆ Ioc (l/2) S.E := Ioc_subset_Ioc_right hu
  refine ⟨?_,hR.like.mono_set hv,hR.gap.mono_set hv,hR.likeVar.mono_set hv,
    hR.gapVar.mono_set hv⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hq : ∀ᵐ t : ℝ ∂volume, t ≠ S.E := by
    rw [ae_iff]
    simp
  filter_upwards [hc,hq] with t ht hn hm
  exact ht ⟨(half_pos hR.path.large).le.trans hm.1.le,
    lt_of_le_of_ne (hm.2.trans hu) hn⟩

end LogSample

theorem Live.good (H : Live X Y u u' a z h b₀) (hw : Wide a h) (hs : scale a h ≤ h)
    (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ)))) (hR : (S₀).Regular (ell h)) :
    (S₀).Good (ell h) (bracketConstant a) :=
  ⟨by linarith [hw.lower],(bracketConstant_pos hw.alpha).le,(H.bounds hw).1,
    (H.bounds hw).2.2,hR.path,hR.restrict (H.controls hw hs hz),H.ceiling hw hz.1⟩

theorem Live.cap (H : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hR : (S₀).Regular (ell h)) (hr : r ∈ Icc (0:ℝ) 1)
    (hs : r < b₀.1.1) (hc : b₀.2 ∈ crossing (capital X Y) z (√(ell h)) r) :
    exp (Z b₀ ((S₀).stop (ell h))) ≤ fee r b₀.1.1 := by
  have hu := hR.path.gstops
  have ht : (S₀).stop (ell h) ≤ (S₀).E := hu.1.2
  refine (hu.2.2.1 _ ⟨hu.1.1,le_rfl⟩).2.trans
    ((exp_le_exp.mpr (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4))).trans ?_)
  exact clock_fee H.inRect.1 hw.step ⟨hr.1,hs⟩ hc

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.controls
#print axioms StableHeat.Growth.Sampling.Live.good
#print axioms StableHeat.Growth.Sampling.Live.cap

