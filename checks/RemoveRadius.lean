import checks.LimitAtFixedRadius

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

lemma drop_radius {v : ℝ → ℝ} (hv : ∀ r, 0 ≤ v r) (ha : 1 < a)
    (he : 0 < ε) (h : ∀ r ∈ Ioo (0:ℝ) (ε/2), v r - penalty a c ε r ≤ y)
    (hx : x ≤ liminf v (𝓝[>] 0)) : x ≤ y := by
  by_contra! hxy
  obtain ⟨z,hz,hz'⟩ := exists_between hxy
  have hb := isBoundedUnder_of_eventually_ge (u := v) (f := 𝓝[>] 0)
    (Eventually.of_forall hv)
  obtain ⟨r,hr,hr',hr''⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (ε/2)
    from Ioo_mem_nhdsGT (half_pos he)).and
    ((eventually_lt_of_lt_liminf (hz'.trans_le hx) hb).and
      ((penalty_limit ha c ε).eventually (gt_mem_nhds (sub_pos.mpr hz))))).exists
  linarith [h r hr]
open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)
open WindowLimit (limitChance open_lower limit_windows cutChance_mem)
variable {d₀ : ℕ → ℝ} {R : Joint.Run a μ D₀} {S : Joint.Run a ν D₀}
  {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field}

variable (q : Share H m) (hc : ∀ n, Couple a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n))
  (hw : Tendsto w₀ atTop (𝓝 m))
  (hl : Tendsto (fun n => WindowLimit.pathLaw a (d₀ n) (μ₀ n) (ν₀ n)) atTop
    (𝓝 (WindowLimit.limitLaw R S)))
  (hε : ε ∈ Ioc (0:ℝ) 1) (hp : 0 < c) (hb : ∀ n, c*ε^p₀ a ≤ w₀ n)
  (hm : MonotoneOn f (Icc 0 (1-ε))) (hf : Continuous f)
local notation "Pₙ" => (fun n => survive a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n) (1-ε) f)
include q hc hw hl hε hp hb hm hf

theorem vanishing_radius (hf' : ∀ s ∈ Icc 0 (1-ε), 0 < f s) :
    (WindowLimit.target R S m).real
      {w | ∀ s ∈ Icc 0 (1-ε), 2*f s ≤ capital R.state S.state s w} ≤ liminf (Pₙ) atTop := by
  let _ := q.prob
  have ht : 1-ε ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr hε.2,sub_lt_self _ hε.1⟩
  have he := limit_windows (WindowLimit.limit_view R S q) ht hf.continuousOn hf' hm
  exact drop_radius (fun _ => measureReal_nonneg) H.ha.1 hε.1
    (fun _ hr => fixed_radius q hc hw hl hε hp hb hm hf hr) he

theorem survives (hf' : ∀ s ∈ Icc 0 (1-ε), 0 < f s)
    (hg : 9/10 ≤ (WindowLimit.target R S m).real
      {w | ∀ s ∈ Icc 0 (1-ε), 2*f s ≤ capital R.state S.state s w}) :
    9/10 ≤ liminf (Pₙ) atTop ∧
    ∀ᶠ n in atTop, Likely (biased a (d₀ n) (μ₀ n) (ν₀ n) (w₀ n)) (1/5)
      (above (excess a (d₀ n) (μ₀ n) (ν₀ n)) (1-ε) f) := by
  have hx := hg.trans (vanishing_radius q hc hw hl hε hp hb hm hf hf')
  have hlb := isBoundedUnder_of_eventually_ge (f := atTop) (u := Pₙ)
    (.of_forall fun n => (survive_mem (hc n) (1-ε) f).1)
  refine ⟨hx,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf
    ((show 1-1/5 < (9:ℝ)/10 by norm_num).trans_le hx) hlb] with n hn
  exact (safe_likely (hc n) (sub_nonneg.mpr hε.2) hm).mpr hn.le

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.drop_radius
#print axioms StableHeat.Cut.ShortDip.vanishing_radius
#print axioms StableHeat.Cut.ShortDip.survives

