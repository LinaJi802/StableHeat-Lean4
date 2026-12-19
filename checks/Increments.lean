import checks.Variation

/-! A diminishing-increments inequality for bounded measurable backgrounds.
The initial trace is compared before passing to a positive time interval. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

def backgroundIncrement (a L : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :=
  Y a L (fun z => f z + g z) t x - Y a L f t x

def secantRate (a L : ℝ) (f g : ℝ → ℝ) (t x : ℝ) :=
  slope a (Y a L f t x) (Y a L (fun z => f z+g z) t x)

namespace Input
variable (H : Input a L f)
include H

lemma heat_trace (hg : Data g) :
    ∃ c ≥ 0, ∀ t > 0, ∀ x, P t g x ≤ E c t * backgroundIncrement a L f g t x := by
  have G := H.plus hg
  obtain ⟨c,hc⟩ := exists_cap H.ha G.raw
  have h₀ (r y) : input L (fun z => f z + g z) r y = input L f r y + P r g y := by
    rw [input,input,P_add H.hf.toBB hg.toBB,add_assoc]
  have hb (r) (_ : 0 < r) (y) : input L f r y ≤ input L (fun z => f z+g z) r y := by
    rw [h₀]; exact le_add_of_nonneg_right (P_nonneg hg.nn _ _)
  have hF := hc.mono H.raw hb
  have hf : Within (input L (fun z => f z+g z)) (Y a L f) :=
    ⟨H.mild.meas,fun _ hr => H.nn hr,fun _ hr y => (H.le hr y).trans (hb _ hr y)⟩
  refine ⟨c,hc.pos,fun t ht x => ?_⟩
  have hj := J_mono G.raw (Ek_rate hc.pos) (hc.tilted_bound hf) (hc.tilted_bound G.mild.within)
    ht (fun _ hr y => hc.tilted_le hf G.mild.within hr.1 y (H.add_bounds hg hr.1 y).1) x
  have e₁ := hF.tilt H.mild t ht x
  have e₂ := hc.tilt G.mild t ht x
  rw [h₀] at e₂
  unfold weighted at e₁ e₂
  rw [backgroundIncrement,mul_sub]
  linarith only [e₁,e₂,hj]

lemma secant_rate (hg : Data g) (hs : 0 < s) (t) :
    RateOn s t (secantRate a L f g) := by
  obtain ⟨c,hc⟩ := exists_cap H.ha (H.plus hg).raw
  have h (r) (hr : 0 < r) (x) := slope_bounds H.ha (H.nn hr x) (H.add_bounds hg hr x).1
  refine ⟨fun _ hr x =>
    (mul_nonneg (zero_lt_one.trans H.ha.1).le
      (rpow_nonneg (H.nn (hs.trans_le hr.1) x) _)).trans (h _ (hs.trans_le hr.1) _).1,
    k c s,(k_rate hc.pos).nn _ hs,?_⟩
  intro r hr x
  have hp := hs.trans_le hr.1
  apply (h _ hp _).2.trans ((hc.rate (H.plus hg).mild.within hp x).trans ?_)
  have := hc.pos
  unfold k size
  gcongr
  exact hr.1

lemma diminishing (hg : Data g) (ht : 0 < t) (x) :
    backgroundIncrement a L f g t x ∈ Icc 0 (Y a L g t x - Y a L zero t x) := by
  have H₀ : Input a L zero := ⟨H.ha,H.hL,data_zero⟩
  have he : (fun z => zero z + g z) = g := by ext; simp [zero]
  rw [← show backgroundIncrement a L zero g t x = Y a L g t x - Y a L zero t x by rw [backgroundIncrement,he]]
  refine ⟨sub_nonneg.mpr (H.add_bounds hg ht x).1,?_⟩
  obtain ⟨c,_,hb⟩ := H₀.heat_trace hg
  have h₁ : Tendsto (fun s => E c s * backgroundIncrement a L zero g t x)
      (𝓝[>] (0:ℝ)) (𝓝 (backgroundIncrement a L zero g t x)) := by
    simpa only [E_zero,one_mul] using!
      ((E_cont c).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul_const
        (backgroundIncrement a L zero g t x)
  apply ge_of_tendsto h₁
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
  have hp : 0 < s := hs
  have hst : s ≤ t := (show s < t from hs').le
  have hc : Cost s t (secantRate a L f g) (secantRate a L zero g) 0 := by
    apply Cost.of_le
    intro r hr y
    have h := hp.trans_le hr.1
    have hleft : Y a L zero r y ≤ Y a L f r y := by
      simpa only [zero,zero_add] using (H₀.add_bounds H.hf h y).1
    have hright : Y a L (fun z => zero z+g z) r y ≤ Y a L (fun z => f z+g z) r y := by
      rw [he]
      have G : Input a L g := ⟨H.ha,H.hL,hg⟩
      simpa only [add_comm] using (G.add_bounds H.hf h y).1
    exact slope_mono H.ha (H₀.nn h y) ((H₀.plus hg).nn h y) hleft hright
  have hh := (H.add_killed hg hp hst).compare
    ((H₀.add_killed hg hp hst).scale hp (E c s)) hp hst (H.secant_rate hg hp t)
    (fun _ hr y => mul_nonneg (E_pos _ _).le
      (sub_nonneg.mpr (H₀.add_bounds hg (hp.trans_le hr.1) y).1))
    (fun y => (H.add_bounds hg hp y).2.trans (hb _ hp y)) hc x
  simpa only [exp_zero,one_mul] using! hh

end Input

#print axioms StableHeat.Mix.Input.diminishing

end StableHeat.Mix
