import StableHeat.Switch.Curve

/-! Integrating over the insertion point and its independent future. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u v : Cut.States} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


open Cut (Target States net Ordered evolve walk)
variable {D₀ : Target} {ϖ : World}

variable {F : Mark → States → World → ℝ≥0∞} {G₀ : Mark → States → ℝ≥0∞}

lemma mark_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (ht : 0 ≤ t) :
    (∫⁻ w, ENNReal.ofReal (net (evolve a d u t w)) ∂base a) = ENNReal.ofReal (net u) := by
  obtain ⟨hi,he⟩ := hu.mean ha hd ht
  exact (ofReal_integral_eq_lintegral_ofReal hi.int hi.nn).symm.trans (congrArg ENNReal.ofReal he)

lemma mwalk_net (a d t) {v : E → States} (hv : Measurable v) (hw : Measurable w) :
    Measurable fun i => ENNReal.ofReal (net (evolve a d (v i) t (w i))) :=
  (Cut.mnet (Cut.mwalk a d hv hw measurable_const)).ennreal_ofReal

namespace Rule
variable (U : Rule)
def average (a d : ℝ) (μ : State) (B K : ℝ) (G₀ : Mark → States → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ ω, flag (U.take a d μ B K ω p)*G₀ p (seed a d μ U.j ω p) ∂base a ∂intensity a

lemma average_mono {G₁ : Mark → States → ℝ≥0∞}
    (h : ∀ p ω, U.take a d μ B K ω p → wipe p.1 ω = ω →
      G₀ p (seed a d μ U.j ω p) ≤ G₁ p (seed a d μ U.j ω p)) :
    U.average a d μ B K G₀ ≤ U.average a d μ B K G₁ := by
  refine lintegral_mono fun p => lintegral_mono_ae ?_
  filter_upwards [wipe_ae a p.1] with ω hw
  by_cases he : U.take a d μ B K ω p
  · exact mul_le_mul_right (h p ω he hw) _
  rw [no he,zero_mul,zero_mul]

lemma average_mul (a d μ B K G₀) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    b*U.average a d μ B K G₀ = U.average a d μ B K (fun p u => b*G₀ p u) := by
  rw [average,average,← lintegral_const_mul' _ _ hb]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_const_mul' _ _ hb]
  exact lintegral_congr fun _ => mul_left_comm .. 

lemma from_future
    (hx : Measurable (uncurry X))
    (hn : ∀ ω p, ¬ valid a U.j p → X ω p = 0)
    (hm : ∀ p, Measurable (uncurry (F p)))
    (he : ∀ p, valid a U.j p → ∀ᵐ ω ∂base a, X (mark a ω p) p =
      flag (U.take a d μ B K ω p)*F p (seed a d μ U.j ω p) (future a p.1 ω))
    (hg : ∀ p ω, U.take a d μ B K ω p → wipe p.1 ω = ω →
      (∫⁻ w, F p (seed a d μ U.j ω p) w ∂base a) = G₀ p (seed a d μ U.j ω p)) :
    counts a X = U.average a d μ B K G₀ := by
  rw [counts_eq _ hx]
  refine lintegral_congr fun p => ?_
  by_cases hv : valid a U.j p
  · refine (lintegral_congr_ae (he p hv)).trans ((future_weighted hv.pos.le
      (U.mtake_past a d μ B K p) (seed_past a d μ U.j p) (hm p)).trans ?_)
    refine lintegral_congr_ae ?_
    filter_upwards [wipe_ae a p.1] with ω hw
    by_cases h : U.take a d μ B K ω p
    · rw [hg p ω h hw]
    rw [no h,zero_mul,zero_mul]
  exact lintegral_congr fun ω => by
    rw [hn _ _ hv,no (fun h : U.take a d μ B K ω p => hv h.1.1),zero_mul]

lemma supply_eq (a d μ B K) :
    U.supply a d μ B K = U.average a d μ B K (fun _ u => ENNReal.ofReal (net u)) := by
  rw [supply,counts_eq a (X := fun ω p => flag (U.take a d μ B K ω p)*
    ENNReal.ofReal (U.massAt a d μ ω p)) ((mflag (U.mtake _ _ _ _ _ measurable_fst measurable_snd)).mul
      (U.mmassAt _ _ _ measurable_fst measurable_snd).ennreal_ofReal)]
  refine lintegral_congr fun p => lintegral_congr_ae ?_
  filter_upwards [wipe_ae a p.1] with ω hw
  rw [flag_eq (U.take_current ..),massAt,wipe_current,hw,net_seed]
  rfl

end Rule
end StableHeat.Selection
