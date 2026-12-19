import checks.ArrivalLaw

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

def lowRate (H : Target) := 3/(5*H.K)
def highRate (H : Target) := 1/H.z
lemma lowRate_pos (H : Target) : 0 < lowRate H := div_pos (by norm_num) (mul_pos (by norm_num) H.hk)
lemma highRate_pos (H : Target) : 0 < highRate H := div_pos one_pos H.hz

variable {A : Set World}

lemma on_paid (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hm : MeasurableSet[flow a p.1] A) :
    onArrival a p A (pay U a d μ B K c) = onArrival a p A (account U a d μ B K c) := by
  let φ := fun u w => ENNReal.ofReal (net (evolve a d u (horizon U.j) w))
  have hf : Measurable (uncurry φ) := mwalk_net _ _ _ measurable_fst measurable_snd
  rw [account_at]
  refine (at_future hs c hm hf ?_ ?_).trans (lintegral_congr_ae ?_)
  · intro ω hn
    rw [pay,no (fun he => hn (accepted_offer he).1),zero_mul]
  · intro ω hw he
    rw [pay,flag_eq (accepted_before _ _ _ _ _ _ _ _ le_rfl),earned,branches,
      wipe_current,hw,he _ (horizon_mem U.j).1]
  filter_upwards [wipe_ae a p.1] with ω hw
  by_cases hb : ω ∈ A ∧ accepted U a d μ B K ω c p
  · have hx : 0 < Selection.credit a d μ U.j (wipe p.1 ω) p := hs.toConditions.gain_pos hc hb.2
    rw [hw] at hx
    exact congrArg₂ (· * ·) rfl (mark_mean hs.ha hs.hd.1
      (seed_couple hs.ha hs.hd.1 hx).order (horizon_mem _).1)
  rw [no hb,zero_mul,zero_mul]

lemma kernel_bounds (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hp : accepted U a d μ B K ω c p) (hw : wipe p.1 ω = ω) :
    let θ := Selection.seed a d μ U.j ω p
    base a (success H U.j a d p.2.1 θ) ∈
      Icc (ENNReal.ofReal (lowRate H)*ENNReal.ofReal (net θ))
        (ENNReal.ofReal (highRate H)*ENNReal.ofReal (net θ)) := by
  have h := (accepted_single hc hs.hj hs.toConditions hs.env hs.tail hp).2
  rw [Rule.massAt,hw] at h
  dsimp only
  rw [net_seed,← ENNReal.ofReal_mul (lowRate_pos H).le,← ENNReal.ofReal_mul (highRate_pos H).le]
  have he := ofReal_measureReal (μ := base a) (s := success H U.j a d p.2.1
    (Selection.seed a d μ U.j ω p))
  exact ⟨(ENNReal.ofReal_le_ofReal h.1).trans_eq he,he.symm.trans_le (ENNReal.ofReal_le_ofReal h.2)⟩

/-- Inequality (4.22) integrated against any event in the history at the
marked time. The complete sequence of independent uniforms is fixed. -/
theorem on_success (hs : Setup a d μ B K H U) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 1)
    (hm : MeasurableSet[flow a p.1] A) :
    onArrival a p A (point U a d μ B K H c) ∈
      Icc (ENNReal.ofReal (lowRate H)*onArrival a p A (account U a d μ B K c))
        (ENNReal.ofReal (highRate H)*onArrival a p A (account U a d μ B K c)) := by
  rw [point_at hs _ hm,account_at,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (highRate H)) _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono_ae <;>
    filter_upwards [wipe_ae a p.1] with ω hw <;>
    by_cases h : ω ∈ A ∧ accepted U a d μ B K ω c p
  · rw [yes h,one_mul,one_mul]
    exact (kernel_bounds hs hc h.2 hw).1
  · rw [no h,zero_mul,mul_zero,zero_mul]
  · rw [yes h,one_mul,one_mul]
    exact (kernel_bounds hs hc h.2 hw).2
  rw [no h,zero_mul,zero_mul,mul_zero]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.on_paid
#print axioms StableHeat.Cut.Concentration.kernel_bounds
#print axioms StableHeat.Cut.Concentration.on_success

