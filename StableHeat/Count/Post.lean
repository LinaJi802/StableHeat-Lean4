import StableHeat.Count.Mean

/-! Conditional integration with pre-arrival information, including the state just after the inserted jump. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}


lemma future_weighted {I : World → Prop} {X : World → E} {ψ : E → World → ℝ≥0∞}
    (ht : 0 ≤ t) (hi : MeasurableSet[flow a t] {ω | I ω}) (hm : Measurable[flow a t] X)
    (hf : Measurable (uncurry ψ)) :
    (∫⁻ ω, flag (I ω)*ψ (X ω) (future a t ω) ∂base a) =
      ∫⁻ ω, flag (I ω)*(∫⁻ w, ψ (X ω) w ∂base a) ∂base a := by
  have hi' : Measurable[flow a t] (fun ω => flag (I ω)) := @mflag _ (flow a t) I hi
  let φ := fun v : ℝ≥0∞ × E => fun w => v.1 * ψ v.2 w
  have hφ : Measurable (uncurry φ) :=
    measurable_fst.fst.mul (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  refine (future_lintegral ht (hi'.prodMk hm) hφ).trans ?_
  exact lintegral_congr fun ω => lintegral_const_mul' _ _ (flag_fin _)

def pre (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  Cut.density a d μ p.1 ω p.2.1
def post (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  Cut.place (Cut.state a d μ p.1 ω) p.2.1 (Cut.J a d (pre a d μ ω p) p.2.2)

lemma pre_nn (a d μ ω p) : 0 ≤ pre a d μ ω p := Cut.density_nn ..
lemma mpre (a d μ) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => pre a d μ (w e) (P e) := Cut.mdensity a d μ hp.fst hw hp.snd.fst
lemma mpost (a d μ) (hw : Measurable w) (hp : Measurable P) :
    Measurable fun e => post a d μ (w e) (P e) := by
  refine Cut.mplace (Cut.mstate _ _ _ hp.fst hw) hp.snd.fst ?_
  have := mpre a d μ hw hp
  unfold Cut.J SPDE.Dynkin.root
  fun_prop
lemma post_past (a d μ p) : Measurable[flow a p.1] fun ω => post a d μ ω p := by
  refine past_map (mpost a d μ measurable_id' measurable_const) fun ω q h => ?_
  rw [post,post,Cut.state_before _ _ _ _ _ _ h,pre,pre,Cut.density,Cut.density,
    Cut.limit_before _ _ _ _ _ _ _ h.le]
lemma post_jump (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < p.1) (hz : 0 ≤ p.2.2) :
    ∀ᵐ ω ∂base a, Cut.Continuation a d μ (mark a ω p) p.1 (post a d μ ω p) (future a p.1 ω) := by
  filter_upwards [Cut.restart ha hd μ ht.le,Cut.good ha hd μ] with ω R hw
  exact R.jump hw hd.le ht p.2.1 hz

lemma offer_past (U : Rule) (a d μ p) : MeasurableSet[flow a p.1] {ω | U.offer a d μ ω p} :=
  ⟨U.moffer _ _ _ measurable_id' measurable_const,fun _ _ h => U.offer_before _ _ _ _ h⟩
lemma mflat (a d L) {m : E → State} {u v : E → ℝ} (hm : Measurable m) (hu : Measurable u)
    (hv : Measurable v) : Measurable fun e => flat a d (m e) L (u e) (v e) :=
  (flicker_ct.measurable.comp (measurable_const.mul
    (Cut.mlimit_of a d (hm.comp measurable_fst) measurable_snd (hu.comp measurable_fst)
      (hv.comp measurable_fst)).ennreal_toReal)).stronglyMeasurable.integral_prod_right'.measurable

lemma post_mean (U : Rule) (a d μ p t x) (ht : 0 ≤ p.1) (hL : 0 ≤ L) :
    (∫⁻ ω, flag (U.offer a d μ ω p)*ENNReal.ofReal
      (flicker (L*Cut.density a d (post a d μ ω p) t (future a p.1 ω) x)) ∂base a) =
    ∫⁻ ω, flag (U.offer a d μ ω p)*ENNReal.ofReal (flat a d (post a d μ ω p) L t x) ∂base a := by
  let φ := fun ν w => ENNReal.ofReal (flicker (L*Cut.density a d ν t w x))
  have hm : Measurable (uncurry φ) := (flicker_ct.measurable.comp (measurable_const.mul
    (Cut.mlimit_of a d measurable_fst measurable_snd measurable_const
      measurable_const).ennreal_toReal)).ennreal_ofReal
  refine (future_weighted ht (offer_past U a d μ p) (post_past a d μ p) hm).trans ?_
  refine lintegral_congr fun ω => congrArg (flag (U.offer a d μ ω p) * ·) ?_
  exact (ofReal_integral_eq_lintegral_ofReal (flat_int _ _ _ _ _ hL)
    (ae_of_all _ fun w => flicker_nn (mul_nonneg hL (Cut.density_nn ..)))).symm

end StableHeat.Selection

