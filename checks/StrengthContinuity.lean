import checks.SecantCost

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

lemma continuous_pair_limit (k : ℝ → ℝ → ℝ) (hk : Continuous (fun z : ℝ × ℝ => k z.1 z.2))
    {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun i => k (f i) (g i)) atTop (𝓝 (k x y)) :=
  (hk.tendsto (x,y)).comp (hf.prodMk_nhds hg)

lemma slope_sequence {f g : ℕ → ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun i => Mix.slope a (f i) (g i)) atTop (𝓝 (Mix.slope a x y)) :=
  continuous_pair_limit (Mix.slope a) (slope_joint ha) hf hg

namespace Input
variable (H : Input a L f)
include H

lemma upwards_kernel (hl : L ≤ l) (ht : 0 < t) (x) :
    Y a l f t x - Y a L f t x ≤ (l-L)*K t x := by
  rcases hl.eq_or_lt with e|e
  · simp [e]
  have hh := (inv_mul_le_iff₀ (sub_pos.mpr e)).mp (H.diff_bounds (sub_pos.mpr e) ht x).2
  rwa [add_sub_cancel] at hh

lemma strength_lipschitz (hl : 0 ≤ l) (ht : 0 < t) (x) :
    |Y a l f t x - Y a L f t x| ≤ |l-L| * K t x := by
  have H' : Input a l f := ⟨H.ha,hl,H.hf⟩
  rcases le_total L l with k|k
  · rw [abs_of_nonneg (sub_nonneg.mpr (H.order_strength k ht x)),abs_of_nonneg (sub_nonneg.mpr k)]
    exact H.upwards_kernel k ht x
  rw [abs_sub_comm,abs_sub_comm l,abs_of_nonneg (sub_nonneg.mpr (H'.order_strength k ht x)),
    abs_of_nonneg (sub_nonneg.mpr k)]
  exact H'.upwards_kernel k ht x

lemma strength_tendsto {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 L)) (hn : ∀ i, 0 ≤ m i)
    (ht : 0 < t) (x) :
    Tendsto (fun i => Y a (m i) f t x) atTop (𝓝 (Y a L f t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hb := ((hm.sub_const L).abs.mul_const (K t x))
  rw [sub_self,abs_zero,zero_mul] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => dist_nonneg) fun i => by
      rw [Real.dist_eq]; exact H.strength_lipschitz (hn i) ht x

lemma rate_limit {m e : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 < e i)
    (ht : 0 < t) (x) :
    Tendsto (fun i => θrate a (m i) (e i) f t x) atTop (𝓝 (rateAt a L f t x)) := by
  have hm' := hm.add he
  rw [add_zero] at hm'
  have h₁ := H.strength_tendsto hm hn ht x
  have h₂ := H.strength_tendsto hm' (fun i => add_nonneg (hn i) (hp i).le) ht x
  unfold rateAt
  rw [← slope_self]
  unfold θrate
  exact slope_sequence H.ha h₁ h₂

end Input

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.upwards_kernel
#print axioms StableHeat.Mix.Input.strength_lipschitz
#print axioms StableHeat.Mix.Input.strength_tendsto
#print axioms StableHeat.Mix.slope_sequence
#print axioms StableHeat.Mix.Input.rate_limit

