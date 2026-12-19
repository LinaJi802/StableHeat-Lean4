import StableHeat.Aim.Select

/-! Freezing a power of the gap at a deterministic switching time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {J : Ω × ℝ → ℝ}


def retain (b r x : ℝ) := if r ≤ x then x^(1-b) else 0
def margin (δ : ℝ) (F : SpaceTime) (X Y : Path Ω) (s : ℝ) (ω : Ω) :=
  gap δ (difference (X s ω) (Y s ω) (F s))
def roll (B : Ω × ℝ → ℝ) (b c L r s : ℝ) (J : Ω × ℝ → ℝ) (m : Ω → ℝ)
    (w : Ω × ℝ) := B w * retain b r (m w.1) * raiseWeight L c s J w
def due (K Z J : Ω × ℝ → ℝ) (c L s : ℝ) (w : Ω × ℝ) :=
  K w + Z w - reprieve L c s J w

def Plan (b c : ℝ) :=
  (b = 7/8 ∧ c ∈ Icc (0:ℝ) 1) ∨ (b = 1/2 ∧ c = 2)

lemma Plan.mode (h : Plan b c) : Mode b := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact mode7
  · exact mode4
lemma Plan.nn (h : Plan b c) : 0 ≤ c := by
  rcases h with ⟨_,hc⟩|⟨_,rfl⟩
  · exact hc.1
  · norm_num
lemma standard : Plan (7/8) 1 := .inl ⟨rfl,zero_le_one,le_rfl⟩
lemma half : Plan (1/2) 2 := .inr ⟨rfl,rfl⟩

lemma retain_nn (b r) (hx : 0 ≤ x) : 0 ≤ retain b r x := by
  unfold retain; split
  · exact rpow_nonneg hx _
  · exact le_rfl
lemma retain_meas (b r) : Measurable (retain b r) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id')
    (measurable_id'.pow_const _) measurable_const

lemma retain_bd (hb : Mode b) (r) (hx : 0 ≤ x) (he : x ≤ y) :
    |retain b r x| ≤ y^(1-b) := by
  rw [abs_of_nonneg (retain_nn _ _ hx)]
  unfold retain; split
  · exact rpow_le_rpow hx he (sub_nonneg.mpr hb.le)
  · exact rpow_nonneg (hx.trans he) _

lemma retain_eq (hb : r ≤ x) (hx : 0 < x) (b) : retain b r x * x^b = x := by
  rw [retain,ite_eq_left hb,← rpow_add hx,sub_add_cancel,rpow_one]

structure Switch {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ η : State}
    (H : Twin N μ η X Y u v) (s t δ L r : ℝ) (F : SpaceTime) (B K : Ω × ℝ → ℝ) : Prop where
  old : Book H s t δ 1 F B K
  hl : 0 ≤ L
  hr : 0 < r
  large : 19/10 ≤ a

namespace Switch
variable (U : Switch H s t δ L r F B K)
include U
omit [IsProbabilityMeasure P]

lemma known : Measurable[ℱ s] (margin δ F X Y s) := by
  have hm := eval_meas (U.old.hF.data ⟨U.old.hs,U.old.le⟩).toBB
  exact measurable_const.add (measurable_const.sub
    ((hm.comp (H.high.adapted s U.old.hs)).sub (hm.comp (H.low.adapted s U.old.hs))).neg.exp)

lemma pos : ∀ᵐ ω ∂P, 0 < margin δ F X Y s ω :=
  H.order.mono fun _ ho => gap_pos U.old.hd
    (nonneg (ho _ ⟨U.old.hs,U.old.le.trans U.old.ht⟩) (U.old.hF.data ⟨U.old.hs,U.old.le⟩))

lemma entry (hb : Mode b) :
    Action P ℱ s t (fun w => retain b r (margin δ F X Y s w.1)) 0 :=
  Action.of_const P ℱ s t ((retain_meas b r).comp U.known)
    (U.pos.mono fun _ hw => retain_bd hb _ hw.le (gap_bd _ _))

end Switch
end StableHeat.Growth
