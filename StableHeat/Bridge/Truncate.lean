import StableHeat.Bridge.Marks

/-! The deleted small part has vanishing pathwise cost. The retained part has a uniform bound. -/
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


def sheet (a d : ℝ) (μ : State) := panel (Cut.density a d μ)
def area (t : ℝ) (U : ℝ × ℝ → ℝ) := ∫ z, U z ∂strip t
variable {d₀ : ℝ}

lemma sheet_nn (a d μ ω z) : 0 ≤ sheet a d μ ω z := Cut.density_nn _ _ _ _ _ _
lemma sheet_meas (a d μ ω) : Measurable (sheet a d μ ω) :=
  (Cut.predictable a d μ).section ω
lemma single_meas (a d μ s t) (hf : Measurable f) : Measurable (uncurry (single a d μ s t f)) :=
  Cut.mreward _ _ _ _ _ (hf.comp measurable_snd)

lemma sheet_budget (t a d μ ω) (hi : Integrable (sheet a d μ ω) (strip t)) :
    Budget (strip t) (sheet a d μ ω) (area t (sheet a d μ ω)) :=
  ⟨ae_of_all _ fun _ => sheet_nn _ _ _ _ _,hi,le_rfl⟩

lemma single_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d₀) (hs : 0 ≤ s)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ C) {ω}
    (hi : Integrable (sheet a d₀ μ ω) (strip t)) :
    Budget (intensity a) (fun p => toll (single a d₀ μ s t f ω p))
      (C^a * area t (sheet a d₀ μ ω)) := by
  refine mark_budget ((single_meas a d₀ μ s t hf).comp (measurable_const.prodMk measurable_id')) hs
    (Cut.reward_time _ _ _ _ _ _ ω) (measurable_const.mul (sheet_meas _ _ _ _))
    ((sheet_budget _ _ _ _ _ hi).scale (rpow_nonneg ((abs_nonneg _).trans (hc 0)) a)) ?_
  intro r hr x
  exact (Cut.mark_toll ha hd μ ω (fun _ => f) hr x).bigger
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hc x) (zero_lt_one.trans ha.1).le)
      (Cut.density_nn _ _ _ _ _ _))

lemma deleted (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d₀) (hs : 0 ≤ s)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ C) {ω}
    (hi : Integrable (sheet a d₀ μ ω) (strip t)) :
    Budget (intensity a) (fun p => toll (single a d₀ μ s t f ω p -
      shape a s t f (sheet a d₀ μ ω) p)) (C^2*Cut.err a d₀ * area t (sheet a d₀ μ ω)) := by
  have hm : Measurable (single a d₀ μ s t f ω) :=
    (single_meas _ _ _ _ _ hf).comp (measurable_const.prodMk measurable_id')
  refine mark_budget (hm.sub (shape_meas a s t hf (sheet_meas _ _ _ _))) hs
    (fun p hp => by simp [single,Cut.reward,shape,hp])
    (measurable_const.mul (sheet_meas _ _ _ _)) ((sheet_budget _ _ _ _ _ hi).scale
      (mul_nonneg (sq_nonneg C) (Cut.err_pos ha hd).le)) ?_
  intro r hr x
  simp only [single,Cut.reward,shape,ite_eq_left hr,Cut.size_J (zero_lt_one.trans ha.1) hd.le]
  exact toll_square ha hd (Cut.density_nn _ _ _ _ _ _) (hc x)

end StableHeat.Joint

