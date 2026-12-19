import StableHeat.Scarce.Convergence

/-! Uniform bounds over a weakly compact set of restart states. -/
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

variable {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ → ℝ} {v : ℕ → ℝ}
open Function (uncurry)


def Fees (a B D C : ℝ) :=
  ∀ j, ∀ K : Set State, IsCompact K → ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ μ ∈ K, mass μ ≤ D → ∀ x ∈ Icc (-1:ℝ) 1,
      Budget region (charge B x (flat a d μ (pulse a (grid j)))) (C*rarity a j)

lemma fees (ha : a ∈ Ioo (1:ℝ) 2) (hB : 1 < B) (hb : B < 3-2*ρ₀) (hD : 0 ≤ D) :
    ∃ C > 0, Fees a B D C := by
  have hb' : B < 3 := by linarith [(rates ha).1]
  let k := min 1 ((3-2*ρ₀-B)/4)
  have hk : k ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (by linarith),min_le_left _ _⟩
  let r := -ρ₀-k
  have hr : -1 < slope B+r := by
    unfold slope r; linarith [show k ≤ (3-2*ρ₀-B)/4 from min_le_right _ _]
  obtain ⟨C,hC,h⟩ := thin ha hk hD
  let L := |cost B r*C| + 1
  refine ⟨L,by unfold L; positivity,fun j K hK => ?_⟩
  by_contra hh
  obtain ⟨e,hl,he⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hh).and_eventually eventually_mem_nhdsWithin)
  have hd (n) : 0 < e n := (he n).2
  have hn n := (he n).1
  push Not at hn
  choose u hu hd' v hv hbad using hn
  obtain ⟨μ,hμ,φ,hφ,hu'⟩ := Cut.state_seq hK hu
  obtain ⟨x,_,ψ,hψ,hx⟩ := isCompact_Icc.tendsto_subseq (fun n => hv (φ n))
  let ι := φ ∘ ψ
  have hu'' : Tendsto (u ∘ ι) atTop (𝓝 μ) := hu'.comp hψ.tendsto_atTop
  have hm : mass μ ≤ D := le_of_tendsto' ((mass_cont.tendsto _).comp hu'') (fun n => hd' _)
  let R := Joint.Run.build ha μ (d := e ∘ ι) (fun n => hd _) ((tendsto_nhds_of_tendsto_nhdsWithin
    hl).comp (hφ.comp hψ).tendsto_atTop)
  have hp := (pulse_pos a (grid_pos j)).le
  have hm' := mainMean_meas R (pulse a (grid j))
  have hg (n) := flat_meas a (e (ι n)) (u (ι n)) (pulse a (grid j))
  have hh' (n) := flat_mem a (e (ι n)) (u (ι n)) hp
  have hlim := fee_lim hB hb' (F := mainMean R (pulse a (grid j)))
    (G := fun n => flat a (e (ι n)) (u (ι n)) (pulse a (grid j))) (v := v ∘ ι)
    hm' (main_mem R hp) hg hh' hx (fun t ht => mixed_mean R hu'' ht hp)
  have hupp : fee B x (mainMean R (pulse a (grid j))) < L*rarity a j := by
    refine lt_of_le_of_lt (charge_budget hB hr hm' (F := mainMean R (pulse a (grid j)))
      (fun t y => (main_mem R hp _ _).1) (mul_pos hC (rarity_pos a j)).le ?_ x).le ?_
    · filter_upwards [ae_mono region_le (h R hm _ ⟨grid_pos j,grid_le j⟩),
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz ht
      rw [mul_assoc]
      exact hz ht.2
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by unfold L; linarith [le_abs_self (cost B r*C)]) (rarity_pos a j)
  obtain ⟨n,hne⟩ := (hlim.eventually (gt_mem_nhds hupp)).exists
  have h₀ := charge_unit hB hb' (F := flat a (e (ι n)) (u (ι n)) (pulse a (grid j)))
    (hg n) (hh' n) (v (ι n))
  exact hbad (ι n) ⟨h₀.nn,h₀.int,hne.le⟩

end StableHeat.Selection

