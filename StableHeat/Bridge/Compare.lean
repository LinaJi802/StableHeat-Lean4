import StableHeat.Bridge.Field

/-! Comparing the two compensators on a sample with coincident schedule sections. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


lemma compare_charge {d₀ : ℝ} {w : World} {g : Mark → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d₀) (hs : 0 ≤ s) (hf : Measurable f)
    (hc : ∀ x, |f x| ≤ C) (hg : Measurable g) (hj : Integrable g (intensity a))
    (hu : Measurable U) (hn : ∀ z, 0 ≤ U z) (hi : Integrable U (strip t))
    (hk : Integrable (sheet a d₀ μ w) (strip t)) :
    (∫ p, toll (single a d₀ μ s t f w p - g p) ∂intensity a) ≤
      4*(4*(C^2*Cut.err a d₀*area t (sheet a d₀ μ w) +
        C^a * Loeb.delta (strip t) (sheet a d₀ μ w) U) +
        (∫ p, toll (shape a s t f U p - g p) ∂intensity a)) := by
  have hm : Measurable (single a d₀ μ s t f w) :=
    (single_meas _ _ _ _ _ hf).comp (measurable_const.prodMk measurable_id')
  have hv := shape_meas a s t hf hu
  have hh := mod_tri hm hv (deleted ha hd hs hf hc hk)
    (shape_gap ha hs hf hc (sheet_meas _ _ _ _) (sheet_nn _ _ _ _) hk hu hn hi)
  have ht := mod_int hv hg (shape_bound ha hs hf hc hu hn hi).int (toll_int hj)
  exact (mod_tri hm hg hh (as_budget ht)).le

lemma residual_limit {d : ℕ → ℝ} {c e : ℕ → ℝ} {m r : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0)) (C : ℝ)
    (hc : Tendsto c L (𝓝 m)) (he : Tendsto e L (𝓝 0)) :
    Tendsto (fun n => 4*(4*(C^2*Cut.err a (d n)*c n + C^a * e n)+r)) L (𝓝 (4*r)) := by
  have h : Tendsto d L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hl.mono_left finer,Eventually.of_forall hd⟩
  have ht := (((((Cut.err_limit ha).comp h).const_mul (C^2)).mul hc).add
    (he.const_mul (C^a))).const_mul 4
  simpa only [comp_apply,mul_zero,zero_mul,add_zero,zero_add] using (ht.add_const r).const_mul 4

end StableHeat.Joint

