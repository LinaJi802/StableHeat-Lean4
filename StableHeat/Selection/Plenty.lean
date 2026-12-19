import StableHeat.Selection.Gate

/-! Lower bound on the integrated score after compact restriction. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}


def rarity (a : ℝ) (j : ℕ) := grid j ^ ρ a (Lambda a)
lemma rarity_pos (a j) : 0 < rarity a j := rpow_pos_of_pos (grid_pos j) _

lemma gate_lower (U : Rule) (a d μ t x) {b ε}
    (hc : b < (base a).real (candidate a d μ U.H U.L U.η U.j t x))
    (hk : (base a).real (Cut.state a d μ t ⁻¹' U.K)ᶜ ≤ ε) :
    ENNReal.ofReal (b-ε) ≤ base a (U.gate a d μ t x) := by
  have hh : candidate a d μ U.H U.L U.η U.j t x ⊆
      U.gate a d μ t x ∪ (Cut.state a d μ t ⁻¹' U.K)ᶜ :=
    fun ω hw => or_iff_not_imp_right.mpr fun h => ⟨hw,not_not.mp h⟩
  have h := hc.trans_le ((measureReal_mono hh).trans (measureReal_union_le _ _))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    (show b-ε ≤ (base a).real (U.gate a d μ t x) by linarith)

lemma score_mean (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 < c)
    (hs : Mix.Screened (Joint.Q a) a L η (Joint.canonicalRun ha μ).state
      (Joint.canonicalRun ha μ).field H c) (j : ℕ) :
    ∃ U : Rule, U.H = relax H ∧ U.L = L ∧ U.η = η ∧ U.j = j ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ENNReal.ofReal (c/32 * rarity a j) ≤ U.total a d μ := by
  let b := c*rarity a j
  have hb : 0 < b := mul_pos hc (rarity_pos a j)
  obtain ⟨K,hK,hm,hk⟩ := compact_states ha μ (show 0 < b/4 by positivity)
  let U : Rule := ⟨relax H,L,η,j,K,hK,hm⟩
  refine ⟨U,rfl,rfl,rfl,rfl,?_⟩
  by_contra hh
  obtain ⟨e,hl,he⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hh).and_eventually eventually_mem_nhdsWithin)
  have hd (n) : 0 < e n := (he n).2
  let R := Joint.Run.build ha μ hd (hl.mono_right nhdsWithin_le_nhds)
  let G := fun n (v : ℝ × ℝ) => base a (U.gate a (e n) μ v.1 v.2)
  have hp : ∀ᵐ v ∂spacetime.restrict slab, ENNReal.ofReal (3*b/4-b/4) ≤
      liminf (fun n => G n v) atTop := by
    filter_upwards [ae_restrict_mem slab_meas,ae_restrict_of_ae hs,
      ae_restrict_of_ae (ae_all_iff.mpr (fun n => density_points ha (hd n) μ))]
      with v hv h₁ h₂
    have ht := slab_time hv
    have he' := h₁ ht ((slab_space hv).trans (by norm_num)) j
    have hu := point_lower R (t := v.1) (x := v.2) ⟨zero_lt_one.trans_le ht.1,h₂⟩ hL H η j
      (3*b/4) ((show 3*b/4 < b by linarith).trans_le he')
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hu] with n hn
    exact gate_lower U a (e n) μ v.1 v.2 hn (hk _ (hd n) _ ht)
  have hf : (∫⁻ _ in slab, ENNReal.ofReal (3*b/4-b/4) ∂spacetime) ≤
      ENNReal.ofReal (c/32 * rarity a j) :=
    (lintegral_mono_ae hp).trans ((lintegral_liminf_le (u := atTop)
      (f := G) (fun _ => U.gate_prob _ _ _)).trans (liminf_le_of_frequently_le'
        (Eventually.frequently (.of_forall fun n => (lt_of_not_ge (he n).1).le))))
  rw [setLIntegral_const,slab_mass,← ENNReal.ofReal_mul (by linarith)] at hf
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    (show c/32 * rarity a j < (3*b/4-b/4)*(1/8) by unfold b at *; linarith))) hf

end StableHeat.Selection
