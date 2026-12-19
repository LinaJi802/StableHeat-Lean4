import checks.StoppedSeeds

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

def Limited (X : ℝ → States) := ∃ C, ∀ t ∈ Icc (0:ℝ) 1, net (X t) ≤ C

lemma limited (ha : 0 < a) (hd : 0 ≤ d) (hp : 0 ≤ p.1)
    (h₁ : Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Good a d μ (mark a ω (loPoint a j p))) :
    Limited (curve a d μ j ω p) := by
  have h := ((h₁.cadlag ha hd).continuous_comp mass_cont).sub
    ((h₂.cadlag ha hd).continuous_comp mass_cont)
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact h
    (isCompact_Icc (a := p.1) (b := p.1+1))).bddAbove
  refine ⟨C,fun t ht => ?_⟩
  have hv := hC (mem_image_of_mem _ (show p.1+t ∈ Icc p.1 (p.1+1) from
    ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩))
  simpa only [Pi.sub_apply,Function.comp_apply,max_eq_left (add_nonneg hp ht.1)] using! hv

/-- Couplings at two ordered points on the full candidate box. Both the time
of the second point and the earlier trial's own terminal time are retained. -/
structure TwoPaths (a d : ℝ) (μ : State) (j : ℕ) (ω : World) (p q : Mark) : Prop where
  ht : p.1 < q.1
  wp : wipe p.1 ω = ω
  wq : wipe q.1 ω = ω
  op : ∀ r, Ordered (curve a d μ j (mark a ω q) p r)
  oq : ∀ r, Ordered (curve a d μ j (mark a ω p) q r)
  rp : regularPair (curve a d μ j (mark a ω q) p)
  rq : regularPair (curve a d μ j (mark a ω p) q)
  bp : Limited (curve a d μ j (mark a ω q) p)
  bq : Limited (curve a d μ j (mark a ω p) q)
  runP : q.1-p.1 ≤ horizon j → ∀ r, 0 ≤ r → curve a d μ j (mark a ω q) p (q.1-p.1+r) =
    evolve a d (stopped a d μ j p q ω) r (future a q.1 ω)
  runQ : ∀ r, 0 ≤ r → curve a d μ j (mark a ω p) q r =
    evolve a d (laterSeed a d μ j ω p q) r (future a q.1 ω)

theorem two_paths (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ j) :
    ∀ᵐ p ∂intensity a, eligible a j p → ∀ᵐ q ∂intensity a, eligible a j q →
      p.1 < q.1 → ∀ᵐ ω ∂base a, TwoPaths a d μ j ω p q := by
  have h := zero_lt_one.trans ha.1
  filter_upwards [full_alternatives ha j (good ha hd μ)] with p hP hp
  filter_upwards [full_alternatives ha j (hP hp)] with q hQ hq ht
  filter_upwards [wipe_ae a p.1,wipe_ae a q.1,hP hp,hQ hq,future_N a (positive_time hq).le]
    with ω wp wq h₁ h₂ he
  have hv {r} (hr : 0 ≤ r) := earlier_path h hd.le ht hq h₁.2.1 h₁.2.2 he hr
  have hi := h₂.2.1.1
  have lo := h₂.2.2.1
  rw [mark_comm] at hi lo
  refine ⟨ht,wp,wq,full_order h hd.le hp h₂.1.2.1 h₂.1.2.2,full_order h hd.le hq hi lo,
    curve_regular h hd.le (positive_time hp).le h₂.1.2.1 h₂.1.2.2,
    curve_regular h hd.le (positive_time hq).le hi lo,
    limited h hd.le (positive_time hp).le h₂.1.2.1 h₂.1.2.2,
    limited h hd.le (positive_time hq).le hi lo,?_,
    fun _ hr => later_path h hd.le ht hq h₁.1 he hr⟩
  intro hs r hr
  have hv₀ := hv (le_refl 0)
  rw [evolve_zero,add_zero] at hv₀
  rw [stopped,min_eq_left hs,hv₀,hv hr]

namespace TwoPaths
variable (h : TwoPaths a d μ j ω p q)
include h

lemma early : wipe p.1 (mark a (mark a ω p) q) = mark a ω q := by
  rw [mark_comm,wipe_current,wipe_insert,ite_eq_right h.ht.ne',h.wp]

lemma late : wipe q.1 (mark a (mark a ω p) q) = mark a ω p := by
  rw [wipe_current,bare _ _ h.ht h.wq]

lemma ordered : Ordered (stopped a d μ j p q ω) := h.op _

lemma terminal_at :
    earned a d μ j (mark a (mark a ω p) q) p =
      net (evolve a d (stopped a d μ j p q ω) (leftTime j p q) (future a q.1 ω)) := by
  rw [earned,branches,h.early]
  rcases le_total (q.1-p.1) (horizon j) with ht|ht
  · rw [← h.runP ht _ (leftTime_nn ..),leftTime,min_eq_left ht,add_sub_cancel]
  rw [leftTime,min_eq_right ht,sub_self,evolve_zero,stopped,min_eq_right ht]

end TwoPaths

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.two_paths
#print axioms StableHeat.Cut.Concentration.TwoPaths.ordered
#print axioms StableHeat.Cut.Concentration.TwoPaths.terminal_at

