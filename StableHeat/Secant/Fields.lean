import StableHeat.Secant.Slopes
import StableHeat.Heat.Response
import StableHeat.Heat.Constant

/-! Background tests added to a Dirac initial condition. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def input (L : ℝ) (f : ℝ → ℝ) (t x : ℝ) := L * K t x + P t f x
def Y (a L : ℝ) (f : ℝ → ℝ) := Heat.V a (input L f)
def pulse (a ε : ℝ) := ε^(-γ a)
def θrate (a L δ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  slope a (Y a L f t x) (Y a (L+δ) f t x)
def diff (a L δ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  δ⁻¹ * (Y a (L+δ) f t x - Y a L f t x)

abbrev zero : ℝ → ℝ := fun _ => 0
lemma data_zero : Data zero := constant_data le_rfl
lemma pulse_pos (a) (hε : 0 < ε) : 0 < pulse a ε := rpow_pos_of_pos hε _

structure Input (a L : ℝ) (f : ℝ → ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hL : 0 ≤ L
  hf : Data f

namespace Input

variable (H : Input a L f)
include H

lemma raw : Free (input L f) :=
  (Free.of_point H.hL).add (Free.of_function H.hf.toBB H.hf.nn)
lemma mild : Mild a (input L f) (Y a L f) := V_mild H.ha H.raw
lemma nn (ht : 0 < t) (x) : 0 ≤ Y a L f t x := H.mild.nn _ ht _
lemma bb (ht : 0 < t) : BB (Y a L f t) := H.mild.within.bb H.raw ht
lemma trajectory : Trajectory (Y a L f) (reaction a (Y a L f)) := H.mild.trajectory H.ha H.raw
lemma le (ht : 0 < t) (x) : Y a L f t x ≤ L*K t x + P t f x := H.mild.within.le _ ht _

lemma dominates (ht : 0 < t) (x) : pointV a L t x ≤ Y a L f t x := by
  exact Heat.monotone H.ha (Free.of_point H.hL) H.raw (point_mild H.ha H.hL) H.mild
    (fun _ _ _ => le_add_of_nonneg_right (P_nonneg H.hf.nn _ _)) ht x

lemma plus (hg : Data g) : Input a L (fun y => f y + g y) := ⟨H.ha,H.hL,H.hf.add hg⟩
lemma bump (hd : 0 ≤ δ) : Input a (L+δ) f := ⟨H.ha,add_nonneg H.hL hd,H.hf⟩

lemma up (hd : 0 ≤ δ) (ht : 0 < t) (x) : Y a L f t x ≤ Y a (L+δ) f t x :=
  Heat.monotone H.ha H.raw (H.bump hd).raw H.mild (H.bump hd).mild
    (fun _ hr y => add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd)
      (K_pos hr y).le) le_rfl) ht x

lemma diff_bounds (hd : 0 < δ) (ht : 0 < t) (x) : diff a L δ f t x ∈ Icc 0 (K t x) := by
  refine ⟨mul_nonneg (inv_pos.mpr hd).le (sub_nonneg.mpr (H.up hd.le ht _)),?_⟩
  have he := comparison H.ha (H.bump hd.le).raw H.raw (H.bump hd.le).mild H.mild
    (Free.of_point hd.le) (fun t ht y => by unfold input point; exact le_of_eq (by ring)) ht x
  exact (inv_mul_le_iff₀ hd).mpr he

lemma add_bounds (hg : Data g) (ht : 0 < t) (x) :
    Y a L f t x ≤ Y a L (fun y => f y+g y) t x ∧
    Y a L (fun y => f y+g y) t x - Y a L f t x ≤ P t g x := by
  have he (r y) : input L (fun y => f y+g y) r y = input L f r y + datum g r y := by
    rw [input,input,datum,P_add H.hf.toBB hg.toBB,add_assoc]
  have h := H.plus hg
  exact ⟨Heat.monotone H.ha H.raw h.raw H.mild h.mild (fun r _ y => by
    rw [he]; exact le_add_of_nonneg_right (P_nonneg hg.nn _ _)) ht x,
    comparison H.ha h.raw H.raw h.mild H.mild (Free.of_function hg.toBB hg.nn)
      (fun r _ y => (he _ _).le) ht x⟩

lemma add_killed (hg : Data g) (hs : 0 < s) (hst : s ≤ t) :
    Killed s t (fun r y => slope a (Y a L f r y) (Y a L (fun z => f z+g z) r y))
      (fun r y => Y a L (fun z => f z+g z) r y - Y a L f r y) := by
  apply (segment ((H.plus hg).trajectory.sub H.trajectory) hs hst).congr
  intro r hr y
  have hp := hs.trans_le hr.1
  unfold reaction
  rw [slope_id H.ha (H.nn hp y) (H.add_bounds hg hp y).1]
  ring

lemma killed (hd : 0 < δ) (hs : 0 < s) (hst : s ≤ t) :
    Killed s t (θrate a L δ f) (diff a L δ f) := by
  apply ((segment ((H.bump hd.le).trajectory.sub H.trajectory) hs hst).scale hs δ⁻¹).congr
  intro r hr y
  have hp := hs.trans_le hr.1
  unfold reaction θrate diff
  rw [mul_left_comm (slope _ _ _) δ⁻¹,slope_id H.ha (H.nn hp y) (H.up hd.le hp y)]
  ring

lemma cap (hd : 0 ≤ δ) : ∃ c ≥ 0, ∀ r > 0, ∀ y, θrate a L δ f r y ≤ k c r := by
  obtain ⟨c,h⟩ := exists_cap H.ha (H.bump hd).raw
  exact ⟨c,h.pos,fun r hr y => (slope_bounds H.ha (H.nn hr y) (H.up hd hr y)).2.trans
    (h.rate (H.bump hd).mild.within hr y)⟩

lemma rate_nn (hd : 0 ≤ δ) (ht : 0 < t) (x) : 0 ≤ θrate a L δ f t x :=
  (mul_nonneg (zero_lt_one.trans H.ha.1).le (rpow_nonneg (H.nn ht x) _)).trans
    (slope_bounds H.ha (H.nn ht x) (H.up hd ht x)).1

lemma rate (hd : 0 ≤ δ) (hs : 0 < s) (T) : RateOn s T (θrate a L δ f) := by
  obtain ⟨c,hc,h⟩ := H.cap hd
  refine ⟨fun r hr => H.rate_nn hd (hs.trans_le hr.1), k c s,
    (k_rate hc).nn _ hs,fun r hr x => (h _ (hs.trans_le hr.1) _).trans ?_⟩
  unfold k size
  gcongr
  exact hr.1

lemma rates_add (hg : Data g) (hd : 0 ≤ δ) (ht : 0 < t) (x) :
    θrate a L δ f t x ≤ θrate a L δ (fun y => f y+g y) t x ∧
    θrate a L δ (fun y => f y+g y) t x - θrate a L δ f t x ≤ a * (P t g x)^(a-1) := by
  have h := H.add_bounds hg ht x
  have h' := (H.bump hd).add_bounds hg ht x
  exact ⟨slope_mono H.ha (H.nn ht _) ((H.bump hd).nn ht _) h.1 h'.1,
    slope_cost H.ha (H.nn ht _) ((H.bump hd).nn ht _) h.1 h'.1 h.2 h'.2⟩

end Input

lemma Y_zero (a L) : Y a L zero = pointV a L := by
  have he : input L zero = point L := by ext; simp [input,point]
  rw [Y,he,pointV]

end StableHeat.Mix
