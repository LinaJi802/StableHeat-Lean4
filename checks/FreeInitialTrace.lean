import checks.IntegrableComparison

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

/-- A killed evolution starting at time zero, with free evolution Q. -/
structure FromZero (Q V u : SpaceTime) : Prop where
  free : Free Q
  inside : Within Q u
  bound : ∃ c, Linear.Clip V Q c
  solution : Evolves Q (insertPotential V u) u

lemma Input.clip_kernel (H : Input a L f) : ∃ c, Linear.Clip (rateAt a L f) K c := by
  obtain ⟨c,hc,hb⟩ := H.cap le_rfl (δ := 0)
  refine ⟨c,Free.kernel,hc,measurable_const.mul (H.mild.meas.pow_const (a-1)),?_,?_⟩
  · exact fun _ hs x => mul_nonneg (zero_lt_one.trans H.ha.1).le (rpow_nonneg (H.nn hs x) _)
  intro s hs x
  simpa only [rateAt,θrate,add_zero,slope_self] using hb s hs x

lemma Input.B_initial (H : Input a L f) : FromZero K (rateAt a L f) (B a L f) :=
  ⟨Free.kernel,H.B_within,H.clip_kernel,H.B_evolves⟩

lemma Linear.Clip.initial (H : Linear.Clip V Q c) :
    FromZero Q V (Linear.limit V c Q) :=
  ⟨H.free,H.limit_within,⟨c,H⟩,H.solution⟩

namespace FromZero
variable (H : FromZero Q V u)
include H

lemma closed_interval (hs : 0 < s) (ht : s ≤ T) : Killed s T V u := by
  obtain ⟨c,hc⟩ := H.bound
  have hF := hc.control H.inside
  have hk := k_rate hc.pos
  have hQ := H.free
  apply segment (F := insertPotential V u) _ hs ht
  refine ⟨H.inside.strip hQ,fun _ hr => hF.bb hQ hr,?_,?_⟩
  · intro l t hl hlt x
    have hi := hF.back_interval hQ hk (hl.trans_le hlt) x
    have ha : AbsolutelyContinuousOnInterval (fun _ => Q t x) 0 t :=
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
    have hp := ha.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
    apply (hp.mono (uIcc_subset_uIcc_right (mem_uIcc_of_le hl.le hlt))).congr
    rw [uIcc_of_le hlt]
    exact fun r hr => (H.solution.transport hQ hF hk (hl.trans_le hr.1) hr.2 _).symm
  · intro l t hl hlt x
    have hi := hF.back_interval hQ hk (hl.trans_le hlt) x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral] with r hr hd
    have hh := (hd (mem_uIcc_of_le (hl.trans hr.1).le hr.2.le) 0 (by simp)).const_add (Q t x)
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
    exact H.solution.transport hQ hF hk (hl.trans hz.1) hz.2.le _

end FromZero

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.clip_kernel
#print axioms StableHeat.Mix.Input.B_initial
#print axioms StableHeat.Mix.Linear.Clip.initial
#print axioms StableHeat.Mix.FromZero.closed_interval

