import StableHeat.Randomized.Mean

/-! Summing future proposal costs over all candidate times, sites and sizes after a restart. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}


lemma shift_box (hs : 1 ≤ s) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v in box, flag (s < v.1)*f (v.1-s,v.2) ∂spacetime) ≤ ∫⁻ v, f v ∂region := by
  let φ := fun v : ℝ × ℝ => (v.1-s,v.2)
  have hp : MeasurePreserving φ ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
    (measurePreserving_sub_right volume s).prod (MeasurePreserving.id volume)
  have h : MeasurableSet {v : ℝ × ℝ | s < v.1} := measurableSet_lt measurable_const measurable_fst
  have he : {v : ℝ × ℝ | s < v.1} ∩ box ⊆ φ ⁻¹' (Ioc (0:ℝ) 1 ×ˢ Icc (-1/4:ℝ) (1/4)) := by
    intro v hv
    exact ⟨⟨sub_pos.mpr hv.1,by dsimp [φ]; linarith [hv.2.1.2]⟩,hv.2.2⟩
  rw [flag_set _ h,Measure.restrict_restrict h,region,
    show (volume.restrict site : Measure ℝ) = volume.restrict (Icc (-1/4:ℝ) (1/4)) from
      Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.prod_restrict,
    ← (hp.restrict_preimage (measurableSet_Ioc.prod measurableSet_Icc)).lintegral_comp hf]
  exact lintegral_mono' (Measure.restrict_mono he
    (Measure.prod_mono Measure.restrict_le_self le_rfl)) le_rfl

def tax (a d : ℝ) (j : ℕ) (B : ℝ) (p : Mark) (ν : State) (q : Mark) :=
  ENNReal.ofReal (proposalRate a j) * (flag (eligible a j q)*(price B (weight a j) p q *
    ENNReal.ofReal (flat a d ν (pulse a (grid j)) (q.1-p.1) q.2.1)))
lemma mtax (a d j B p) {m : E → State} (hm : Measurable m) (hq : Measurable Q) :
    Measurable (fun e => tax a d j B p (m e) (Q e)) :=
  measurable_const.mul ((mflag (meligible _ _ hq)).mul ((mprice _ _ measurable_const hq).mul
    (mflat _ _ _ hm (hq.fst.sub_const _) hq.snd.fst).ennreal_ofReal))

lemma tax_bound (ha : a ∈ Ioo (1:ℝ) 2) (hp : 1 ≤ p.1)
    (hu : Budget region (charge B p.2.1 (flat a d ν (pulse a (grid j)))) (C*rarity a j)) :
    (∫⁻ q, tax a d j B p ν q ∂intensity a) ≤ ENNReal.ofReal (2*C*rate a) := by
  let f := flat a d ν (pulse a (grid j))
  let g := fun v : ℝ × ℝ => ENNReal.ofReal (weight a j * charge B p.2.1 f v)
  have hm : Measurable g := (measurable_const.mul (charge_m B p.2.1
    (F := f) (flat_meas ..))).ennreal_ofReal
  let φ := fun v : ℝ × ℝ => flag (p.1 < v.1)*g (v.1-p.1,v.2)
  have he : tax a d j B p ν = fun q =>
      ENNReal.ofReal (proposalRate a j) * (flag (eligible a j q)*φ (q.1,q.2.1)) := by
    funext q
    simp only [tax,price,φ,g,charge,kernel,sep,f]
    rw [← mul_assoc (weight a j),
      ENNReal.ofReal_mul (mul_nonneg (weight_pos ..).le (rpow_nonneg (distance_nn ..) _)),mul_assoc]
  have hφ : Measurable φ := (mflag (measurableSet_lt measurable_const measurable_fst)).mul
    (hm.comp ((measurable_fst.sub_const _).prodMk measurable_snd))
  rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,eligible_integral _ _ hφ,
    ← mul_assoc,scaled_band ha]
  refine le_trans (mul_le_mul_right ((shift_box hp hm).trans (hu.scale (weight_pos ..).le).cap) _) ?_
  rw [← ENNReal.ofReal_mul (mul_pos two_pos (intensityBand_pos ha _)).le,← rate_eq ha j]
  exact le_of_eq (by congr 1; ring)

def Affordable (a d B C : ℝ) (U : Rule) : Prop :=
  ∀ ν ∈ U.K, ∀ p, eligible a U.j p → ∀ v ≥ 0, U.check a p.2.1 ν v →
    (∫⁻ q, tax a d U.j B p (Cut.place ν p.2.1 (Cut.J a d v p.2.2)) q ∂intensity a) ≤
      ENNReal.ofReal (2*C*rate a)

lemma affordable (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule)
    (hf : Fees a B (U.H.c₃+major a U.H) C) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Affordable a d B C U := by
  let D := max 1 (major a U.H)
  obtain ⟨E,hE,h⟩ := Cut.compact_place U.compact D
  filter_upwards [self_mem_nhdsWithin,hf U.j E hE] with d hd hfee ν hν p hp v hv hc
  have ha' := zero_lt_one.trans ha.1
  have hx : |p.2.1| ≤ 1 := (box_space hp.1).trans (by norm_num)
  have he := jump_cap ha (show 0 < d from hd).le hv hc.1.1 (show p.2.2 < 2*radius a U.j from
    ((fullBand_eq ha' U.j) ▸ hp.2 : p.2.2 ∈ Ico (radius a U.j) (2*radius a U.j)).2).le
  have hle := he.trans (mul_le_of_le_one_right (major_pos ..).le (weight_le ha U.j))
  refine tax_bound ha (box_time hp.1).1 (hfee _ (h ν hν _ (abs_le.mp
    (hx.trans (le_max_left ..))) _ ⟨Cut.J_nn ..,hle.trans (le_max_right ..)⟩) ?_ _ (abs_le.mp hx))
  rw [Cut.place_mass _ _ (Cut.J_nn ..)]
  exact add_le_add hc.1.2.1 hle

end Randomized
end StableHeat.Selection

