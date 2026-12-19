import StableHeat.Gap.Change

/-! Right slope estimate for the Gaussian energy by variation of constants. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


lemma diff_sq (hf : MemLp f 2 m) (hg : MemLp g 2 m) (b : ℝ) :
    dot (fun x => (f x-g x)/b) (fun x => f x+g x) = (normSq f - normSq g)/b := by
  rw [dot,normSq,normSq,← integral_sub (square_int hf) (square_int hg),← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma source_pair (a r : ℝ) (f) :
    dot (sourceRate a r f) (fun x => f x + f x) = -(2/r)*toll (StableHeat.W a) f := by
  rw [dot,toll,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sourceRate]; ring

def lower (Q : Frame a) (r : ℝ) (f : ℝ → ℝ) :=
  2/r*(p a*normSq f - (p a-Lambda a)*(dot f Q.G.unit)^2 - toll (StableHeat.W a) f)

def boundStep (Q : Frame a) (u : SpaceTime) (r t : ℝ) :=
  dot (changeRate u r t) (fun x => state u t x + step u r t x) - lower Q r (step u r t)

lemma lower_limit {Q : Frame a} {A : SpaceTime} (h : Approach (𝓝[>] r) A f) :
    Tendsto (fun t => lower Q r (A t)) (𝓝[>] r) (𝓝 (lower Q r f)) :=
  (((h.norm.const_mul (p a)).sub (((h.pair (.const Q.G.unit_mem.f_mem _)).pow 2).const_mul
    (p a-Lambda a))).sub (h.potential Q.W_bd)).const_mul _

lemma lower_le (Q : Frame a) (hr : 0 < r) (hf : H1 f v) :
    lower Q r f ≤ normSq v / r := by
  have h := (variational Q.ha Q.G).2 f v hf
  rw [cost_eq Q.W_bd hf] at h
  rw [lower,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hr]
  linarith only [h]

namespace Family
variable {Q : Frame a} (H : Family Q s T u D)
include H

lemma step_limit (hr : r ∈ Ioo s T) (h₀ : dot (state u r) Q.G.unit = 0) :
    Tendsto (boundStep Q u r) (𝓝[>] r) (𝓝 (-(2*p a/r)*normSq (state u r))) := by
  have hp := H.hs.trans hr.1
  have hv := H.free_limit hr
  have hh : Approach (𝓝[>] r) (state u) (state u r) :=
    H.state_limit ⟨hr.1,hr.2.le⟩ (τ := id) nhdsWithin_le_nhds ((nearby hr hp).mono
      (fun _ h => h.1))
  have he := ((H.change_limit hr).pair (hh.add hv)).sub (lower_limit (Q := Q) hv)
  rw [source_pair,lower,h₀,show -(2/r)*toll (StableHeat.W a) (state u r) -
    2/r*(p a*normSq (state u r)-(p a-Lambda a)*(0:ℝ)^2-toll (StableHeat.W a) (state u r))
    = -(2*p a/r)*normSq (state u r) by ring] at he
  exact he

lemma norm_slope (hr : r ∈ Ioo s T) (ht : t ∈ Ioc r T) :
    (normSq (state u t)-normSq (state u r))/(t-r) ≤ boundStep Q u r t := by
  have hp := H.hs.trans hr.1
  have hh := sub_pos.mpr ht.1
  have he := Ioo_subset_Icc_self hr
  obtain ⟨v,hv,h⟩ := heat_energy hp ht.1 (H.meas he) (H.mem he)
  change normSq (step u r t) + (t-r)/r * normSq v ≤ normSq (state u r) at h
  have hm : H1 (step u r t) v := hv
  have h₁ := lower_le Q hp hm
  have ht' : MemLp (state u t) 2 m := H.mem ⟨(hr.1.trans ht.1).le,ht.2⟩
  unfold boundStep changeRate
  rw [diff_sq ht' hm.f_mem]
  apply le_trans _ (sub_le_sub_left h₁ _)
  rw [le_sub_iff_add_le,show normSq v / r = ((t-r)/r * normSq v)/(t-r) by field_simp,
    ← add_div,div_le_div_iff_of_pos_right hh]
  linarith only [h]

end Family

end StableHeat.Gap

