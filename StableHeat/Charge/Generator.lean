import StableHeat.Charge.Space

/-! Cancellation after integration in space. Only a nonnegative intensity and the extra change of test remain. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def source (a : ℝ) (V : ℝ → ℝ) := fun y => (V y)^a
def stateVec (V W f g : ℝ → ℝ) : Jet.Vec Jet.Tri := ![spread V f g,pair g V,pair g W]
def impact (a : ℝ) (V W f g : ℝ → ℝ) (p : ℝ × ℝ) : Jet.Vec Jet.Tri :=
  ![offset a (f p.1) (g p.1) (V p.1)*p.2,
    base a (g p.1) (V p.1)*p.2,base a (g p.1) (W p.1)*p.2]

lemma power_data (h : Data V) (ha : 0 ≤ a) : Data (source a V) :=
  ⟨h.pow ha h.nn,fun _ => rpow_nonneg (h.nn _) _⟩

lemma supdiff (ha : 1 < a) (hV : Data V) (hW : Data W) :
    ∃ C, ∀ y, W y^(a-1)-V y^(a-1) ≤ C := by
  obtain ⟨C,hC⟩ := (power_data hW (sub_nonneg.mpr ha.le)).bound
  exact ⟨C,fun y => (sub_le_self _ (rpow_nonneg (hV.nn _) _)).trans
    ((le_abs_self _).trans (hC y))⟩

namespace Scene

lemma integrated (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hV : Data V) (hW : Data W)
    (hw : V ≤ W) (hb : Mode b) (hd : 0 < δ) :
    (∫ y, markValue a b (slope δ (spread V f g)) (f y) (g y) (V y) (W y)) =
      pair g (source a W) - spread (source a V) f g * (b*slope δ (spread V f g)) -
        (intensityAt a b δ V f g+premium a b δ V W f g) := by
  let k := slope δ (spread V f g)
  have hk : 0 ≤ k := (slope_pos hd (h.nn hV)).le
  have hp := (zero_lt_one.trans ha.1).le
  have hi := h.high.integral (power_data hV hp).toBB
  have hj := h.low.integral (power_data hV hp).toBB
  have hl := h.low.integral (power_data hW hp).toBB
  have hu := h.budget ha hV hb hk
  obtain ⟨_,hm⟩ := supdiff ha.1 hV hW
  have hv := (h.premium_bound ha hV hW hw hb hd hm).1
  let F := fun y => f y*source a V y - g y*source a V y
  have hF : Integrable F := hi.sub hj
  let G := fun y => g y * source a W y - F y * (b*k)
  have hG : Integrable G := hl.sub (hF.mul_const _)
  let H := fun y => budgetAt a b k V f g y + extraAt a b k V W f g y
  have hH : Integrable H := hu.add hv
  have eq (y) : markValue a b k (f y) (g y) (V y) (W y) = G y - H y := by
    simp only [markValue,budgetAt,extraAt,source,H,G,F]; ring
  change (∫ y, markValue a b k (f y) (g y) (V y) (W y)) = _
  simp only [eq]
  rw [integral_sub hG hH]
  unfold G H
  rw [integral_sub hl (hF.mul_const _),integral_add hu (h.premium_bound ha hV hW hw hb hd hm).1,
    integral_mul_const]
  unfold F
  rw [integral_sub hi hj]
  rfl

lemma generator (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hV : Data V) (hW : Data W)
    (hw : V ≤ W) (hb : Mode b) (hd : 0 < δ)
    (hi : Integrable (fun z => (test δ b).rem (stateVec V W f g)
      (impact a V W f g z)) (volume.prod (nu a))) :
    (test δ b).dir (stateVec V W f g) (stateVec (source a V) (source a W) f g) +
      (∫ z, (test δ b).rem (stateVec V W f g) (impact a V W f g z) ∂volume.prod (nu a)) =
      -(tilt δ b (spread V f g) (pair g W) *
        (intensityAt a b δ V f g+premium a b δ V W f g)) := by
  rw [integral_prod _ hi,test_dir]
  have he : (fun y => ∫ z, (test δ b).rem (stateVec V W f g) (impact a V W f g (y,z)) ∂nu a)
      =ᵐ[volume] fun y => tilt δ b (spread V f g) (pair g W) *
        markValue a b (slope δ (spread V f g)) (f y) (g y) (V y) (W y) := by
    filter_upwards [h.order] with y hy
    exact mark_eq (j := fun z => impact a V W f g (y,z)) ha hb hd (q := stateVec V W f g)
      (h.nn hV) (h.low.nn _) hy (hV.nn _) (hw y) (fun _ => rfl) (fun _ => rfl)
  rw [integral_congr_ae he,integral_const_mul,h.integrated ha hV hW hw hb hd]
  change tilt δ b (spread V f g) (pair g W) * (b*slope δ (spread V f g) *
    spread (source a V) f g - pair g (source a W)) + _ = _
  ring

lemma ratio (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hap : 19/10 ≤ a)
    (hV : Data V) (hd : 0 < δ) :
    101/50 * intensityAt a (7/8) δ V f g ≤ intensityAt a (1/2) δ V f g := by
  have hk := (slope_pos hd (h.nn hV)).le
  rw [intensityAt,← integral_const_mul]
  refine integral_mono_ae ((h.budget ha hV mode7 hk).const_mul _) (h.budget ha hV mode4 hk) ?_
  filter_upwards [h.order] with y hy
  exact price_ratio ha hap hk (mul_nonneg (hV.nn y) (root_nonneg _ (h.low.nn _)))
    (offset_nn (zero_lt_one.trans ha.1) (h.low.nn _) hy (hV.nn _))

end Scene

@[simp] lemma no_fee (a b δ V f g) : premium a b δ V V f g = 0 := by
  simp [premium,extraAt,fee,extra]
@[simp] lemma no_cost (a δ V f g) : intensityAt a 1 δ V f g = 0 := by
  simp [intensityAt,budgetAt,price,charge,loss,gain]

end StableHeat.Growth
