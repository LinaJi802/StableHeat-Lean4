import StableHeat.Joint.Cadlag

/-!
# Rational-time limits of signed closed martingales

Separate the terminal value into a difference of two nonnegative
integrable random variables. Use the simultaneous upcrossing and maximal
bounds on each rational skeleton.
-/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Cross
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {I : ℝ → Ω → ℝ}

def Sides (y : ℝ → ℝ) : Prop :=
  ∀ (l : Filter ℝ) [l.NeBot] (t : ℝ), 0 ≤ t → Side l t →
    (∀ᶠ r in l, r ∈ rat ∧ 0 ≤ r) → ∃ x, Tendsto y l (𝓝 x)

variable [IsProbabilityMeasure P] {g : Ω → ℝ}

lemma conditional_sides_nn (ℱ : Filtration ℝ m) (hg : Integrable g P)
    (hn : ∀ w, 0 ≤ g w) :
    ∀ᵐ w ∂P, Sides (fun t => P[g | ℱ t] w) := by
  have hd : rat.Countable := countable_range _
  have h : Fair P ℱ rat (fun t => P[g | ℱ t]) g :=
    ⟨hd,fun _ _ => stronglyMeasurable_condExp.measurable,fun _ _ => integrable_condExp,
      hg,hn,fun t _ _ hA => setIntegral_condExp (ℱ.le t) hg hA⟩
  have hnn : ∀ᵐ w ∂P, ∀ r ∈ rat, 0 ≤ P[g | ℱ r] w :=
    (ae_ball_iff hd).mpr fun r _ => condExp_nonneg (ae_of_all _ hn)
  filter_upwards [h.bounded,h.cluster,hnn] with w hb hc hw
  obtain ⟨n,hn'⟩ := hb
  intro l hne t _ hs hr
  have he : ∀ᶠ r in l, P[g | ℱ r] w ∈ Icc (0:ℝ) (n+1) :=
    hr.mono fun r hp => ⟨hw r hp.1,hn' r hp.1 hp.2⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_mapClusterPt (f := l)
    (u := fun t => P[g | ℱ t] w) (le_principal_iff.mpr he)
  refine ⟨x,isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt he ?_⟩
  intro y hy hk
  exact le_antisymm (hc l t hs hr x y hx.1 hm hk) (hc l t hs hr y x hy.1 hk hm)

theorem conditional_sides (ℱ : Filtration ℝ m) (hg : Integrable g P) :
    ∀ᵐ w ∂P, Sides (fun t => P[g | ℱ t] w) := by
  have hd : rat.Countable := countable_range _
  have he : ∀ᵐ w ∂P, ∀ t ∈ rat, P[g + (fun w => |g w|) | ℱ t] w =
      P[g | ℱ t] w + P[fun w => |g w| | ℱ t] w :=
    (ae_ball_iff hd).mpr fun t _ => condExp_add hg hg.abs (ℱ t)
  have hn : ∀ w, 0 ≤ (g + fun w => |g w|) w :=
    fun w => by simp only [Pi.add_apply]; linarith only [neg_le_abs (g w)]
  filter_upwards [he,conditional_sides_nn ℱ (hg.add hg.abs) hn,
    conditional_sides_nn ℱ hg.abs (fun _ => abs_nonneg _)] with w hw h₁ h₂
  intro l hne t ht hs hr
  obtain ⟨x,hx⟩ := h₁ l t ht hs hr
  obtain ⟨y,hy⟩ := h₂ l t ht hs hr
  refine ⟨x-y,(hx.sub hy).congr' ?_⟩
  filter_upwards [hr] with r he'
  simp only [hw r he'.1,add_sub_cancel_right]

end StableHeat.Paper
