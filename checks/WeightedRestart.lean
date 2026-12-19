import checks.OfferFubini

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


variable {F : World → Coins → Mark → Prop}

namespace Seen
variable (h : Seen U a d μ F)
include h

lemma past_factor (p t x) (ht : 0 ≤ p.1) (hL : 0 ≤ L) :
    (∫⁻ ω, chanceOf F (mark a ω p) p*ENNReal.ofReal
      (flicker (L*Cut.density a d (post a d μ ω p) t (future a p.1 ω) x)) ∂base a) =
    ∫⁻ ω, chanceOf F (mark a ω p) p*ENNReal.ofReal (flat a d (post a d μ ω p) L t x) ∂base a := by
  let φ := fun ν w => ENNReal.ofReal (flicker (L*Cut.density a d ν t w x))
  have hm : Measurable (uncurry φ) := (flicker_ct.measurable.comp (measurable_const.mul
    (Cut.mlimit_of a d measurable_fst measurable_snd measurable_const
      measurable_const).ennreal_toReal)).ennreal_ofReal
  refine (future_weight ht (h.chance_past p) (post_past a d μ p) hm).trans ?_
  refine lintegral_congr fun ω => congrArg (chanceOf F (mark a ω p) p * ·) ?_
  exact (ofReal_integral_eq_lintegral_ofReal (flat_int _ _ _ _ _ hL)
    (ae_of_all _ fun w => flicker_nn (mul_nonneg hL (Cut.density_nn ..)))).symm

lemma weighted_single (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (B) (hp : eligible a U.j p) (ht : p.1 < q.1) :
    ∀ᵐ ω ∂base a, ENNReal.ofReal (floorValue (relax U.H)) *
      weightedPair U a d μ B F (mark a (mark a ω p) q) p q ≤
        (ENNReal.ofReal (proposalRate a U.j) * price B (weight a U.j) p q) *
        (chanceOf F (mark a ω p) p*ENNReal.ofReal (flicker
          (pulse a (grid U.j)*Cut.density a d (post a d μ ω p)
            (q.1-p.1) (future a p.1 ω) q.2.1))) := by
  have hs := zero_lt_one.trans_le (box_time hp.1).1
  have hz := (radius_pos ..).le.trans
    ((fullBand_eq (zero_lt_one.trans ha.1) U.j) ▸ hp.2 :
      p.2.2 ∈ Ico (radius a U.j) (2*radius a U.j)).1
  filter_upwards [post_jump ha hd μ hs hz,wipe_ae a q.1] with ω R he
  have hr := R.density_eq (sub_pos.mpr ht) q.2.1
  rw [add_sub_cancel] at hr
  have heq : chanceOf F (mark a (mark a ω p) q) p = chanceOf F (mark a ω p) p :=
    lintegral_congr fun u => flag_eq (h.past _ u ht)
  rw [weightedPair,heq,chance_current,← hr]
  have hh := weighted_lower U a d μ (mark a ω p) q (by rw [wipe_insert,ite_eq_right ht.ne,he])
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right (mul_le_mul_right hh
    (price B (weight a U.j) p q)) (chanceOf F (mark a ω p) p)).trans_eq ?_)
  · ac_rfl
  · ac_rfl

lemma weighted_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (B p q) :
    ENNReal.ofReal (floorValue (relax U.H)) *
      (∫⁻ ω, weightedPair U a d μ B F (mark a (mark a ω p) q) p q ∂base a) ≤
    ∫⁻ ω, chanceOf F (mark a ω p) p * tax a d U.j B p (post a d μ ω p) q ∂base a := by
  rcases le_or_gt q.1 p.1 with ht|ht
  · simp [weightedPair,price_zero _ _ ht]
  by_cases hp : eligible a U.j p
  · by_cases hq : eligible a U.j q
    · have hs := zero_le_one.trans (box_time hp.1).1
      have hfin : ENNReal.ofReal (proposalRate a U.j) * price B (weight a U.j) p q ≠ ∞ := by
        rw [price_eq _ _ ht]; finiteness
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae (h.weighted_single ha hd B hp ht)).trans ?_
      rw [lintegral_const_mul' _ _ hfin,h.past_factor p _ _ hs (pulse_pos a (grid_pos U.j)).le,
        ← lintegral_const_mul' _ _ hfin]
      refine lintegral_mono fun ω => le_of_eq ?_
      rw [tax,yes hq,one_mul]
      ac_rfl
    simp [weightedPair,chance_zero _ _ _ _ hq]
  simp [weightedPair,h.unsupported hp]


end Seen

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Seen.past_factor
#print axioms StableHeat.Selection.Randomized.Seen.weighted_single
#print axioms StableHeat.Selection.Randomized.Seen.weighted_mean

