import checks.ContinuityOfRecentering

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

lemma failing_cutoffs {Z : ℝ → Prop} (h : ∃ᶠ d in 𝓝[>] (0:ℝ), Z d) :
    ∃ D : ℕ → ℝ, StrictAnti D ∧ Tendsto D atTop (𝓝[>] 0) ∧ ∀ n, Z (D n) ∧ 0 < D n := by
  let E := {d | Z d ∧ 0 < d}
  have hf : ∃ᶠ d in 𝓝[>] (0:ℝ), d ∈ E := h.and_eventually eventually_mem_nhdsWithin
  have hg : IsGLB E 0 := by
    refine ⟨fun _ he => he.2.le,fun y hy => le_of_not_gt fun hp => ?_⟩
    obtain ⟨d,hd,hl⟩ := (hf.and_eventually
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hp))).exists
    exact hl.not_ge (hy hd)
  obtain ⟨D,hD,hp,hl,hz⟩ := hg.exists_seq_strictAnti_tendsto_of_notMem
    (fun h₀ => lt_irrefl _ h₀.2) hf.exists
  exact ⟨D,hD,tendsto_nhdsWithin_iff.mpr ⟨hl,.of_forall hp⟩,hz⟩

lemma ledger_recenter (a x) (hL : 0 ≤ L) (i) (μ : State) :
    Mix.ledger a L 0 i (recenter x μ) = Mix.ledger a L x i μ := by
  apply Finset.sum_congr rfl
  intro j _
  have hf := (Mix.grid_local a hL le_rfl (j+1)).hg
  unfold Mix.bill Mix.Z
  rw [show ∀ g, Mix.obs (recenter x μ) 0 g = SPDE.eval (recenter x μ) g from
    fun g => by rw [Mix.obs]; congr 1; funext y; simp [Mix.center],recenter_eval x μ hf.meas]

theorem centered_subseq {K : Set State} (hK : IsCompact K) {u : ℕ → State}
    {v w : ℕ → ℝ} (hu : ∀ i, u i ∈ K) (hv : ∀ i, v i ∈ Icc (-B) B)
    (hw : ∀ i, w i ∈ Icc c B) :
    ∃ μ x m, (x,m) ∈ (Icc (-B) B) ×ˢ Icc c B ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 x) ∧
      Tendsto (w ∘ φ) atTop (𝓝 m) ∧
      Tendsto (fun i => recenter (v (φ i)) (u (φ i))) atTop (𝓝 μ) ∧
      Tendsto (fun i => recenter (v (φ i)) (place (u (φ i)) (v (φ i)) (w (φ i))))
        atTop (𝓝 (place μ 0 m)) := by
  obtain ⟨μ,_,φ,hφ,hd⟩ := state_seq (compact_recenter hK B)
    (u := fun i => recenter (v i) (u i))
    (fun i => mem_image_of_mem _ (show (u i,v i) ∈ K ×ˢ Icc (-B) B from ⟨hu i,hv i⟩))
  have hb i := show (v (φ i),w (φ i)) ∈ (Icc (-B) B) ×ˢ Icc c B from ⟨hv _,hw _⟩
  obtain ⟨⟨x,m⟩,hxm,ψ,hψ,hh⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hb
  have hh' := hd.comp hψ.tendsto_atTop
  refine ⟨μ,x,m,hxm,φ ∘ ψ,hφ.comp hψ,hh.fst_nhds,hh.snd_nhds,hh',?_⟩
  simp_rw [recenter_place]
  exact ((cplace (E := State × ℝ) continuous_fst (continuous_const (y := 0))
    continuous_snd).tendsto (μ,m)).comp (hh'.prodMk_nhds hh.snd_nhds)

end StableHeat.Cut

#print axioms StableHeat.Cut.failing_cutoffs
#print axioms StableHeat.Cut.ledger_recenter
#print axioms StableHeat.Cut.centered_subseq

