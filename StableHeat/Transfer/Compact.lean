import StableHeat.Transfer.Ledger

/-! Sequential compactness from countably many separating heat observations. Uniformity for deterministic cutoff pairs. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


lemma compact_first {K : Set State} (hK : IsCompact K) :
    FirstCountableTopology K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φ := fun m : K => fun n : ℕ => fun q : ℚ => M (mesh n) q m
  have hc : Continuous Φ := continuous_pi fun n => continuous_pi fun q =>
    (Joint.M_cont (mesh_pos n) q).comp continuous_subtypeVal
  have hi : Function.Injective Φ := by
    intro μ ν h
    exact Subtype.ext (Joint.identify fun n q => congrFun (congrFun h n) q)
  exact (hc.isClosedEmbedding hi).isEmbedding.firstCountableTopology

lemma state_seq {K : Set State} (hK : IsCompact K) {u : ℕ → State}
    (hu : ∀ i, u i ∈ K) : ∃ μ ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ := compact_first hK
  obtain ⟨μ,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq (fun n => (⟨u n, hu n⟩ : K))
  exact ⟨μ,μ.property,φ,hφ,(continuous_subtypeVal.tendsto _).comp hl⟩

lemma uniform_checkpoints (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 < c)
    (hz : 0 < z) (hg : GridGain.{0} a b k L C c z)
    (j : ℕ) {K : Set State} (hK : IsCompact K) (B : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ ν ∈ K, ∀ x ∈ Icc (-B) B, ∀ m ∈ Icc (c*grid j^StableHeat.p a) B,
      (∀ i ≤ j, Mix.ledger a L x i ν ≤ k*i+C) →
      Likely (biased a d (place ν x m) ν m) (3/20) (AtGrid (excess a d (place ν x m) ν) j b (z/2)) := by
  by_contra hh
  have he := (Filter.Frequently.and_eventually (not_eventually.mp hh) eventually_mem_nhdsWithin)
  obtain ⟨D,hD,hbad⟩ := exists_seq_forall_of_frequently he
  have hd (n) : 0 < D n := (hbad n).2
  have hn n := (hbad n).1
  push Not at hn
  choose v hv u hu w hw hl hs using hn
  obtain ⟨ν,hν,φ,hφ,hv'⟩ := state_seq hK hv
  have hm n := show (u (φ n),w (φ n)) ∈ (Icc (-B) B) ×ˢ (Icc (c*grid j^StableHeat.p a) B) from
    ⟨hu _,hw _⟩
  obtain ⟨⟨x,m⟩,hxm,ψ,hψ,hLim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hm
  let ι := φ ∘ ψ
  have hv'' : Tendsto (v ∘ ι) atTop (𝓝 ν) := hv'.comp hψ.tendsto_atTop
  have hx : Tendsto (u ∘ ι) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hLim
  have hw' : Tendsto (w ∘ ι) atTop (𝓝 m) := (continuous_snd.tendsto _).comp hLim
  have ht : Tendsto (D ∘ ι) atTop (𝓝 0) :=
    (tendsto_nhds_of_tendsto_nhdsWithin hD).comp (hφ.comp hψ).tendsto_atTop
  have hu' : Tendsto (fun n => place (v (ι n)) (u (ι n)) (w (ι n))) atTop (𝓝 (place ν x m)) :=
    ((cplace (E := State × ℝ × ℝ) continuous_fst continuous_snd.fst continuous_snd.snd).tendsto
      (ν,x,m)).comp (hv''.prodMk_nhds (hx.prodMk_nhds hw'))
  have hp := mul_pos hc (rpow_pos_of_pos (grid_pos j) (StableHeat.p a))
  have hpos : 0 < m := hp.trans_le hxm.2.1
  let R := Joint.Run.build ha (place ν x m) (d := D ∘ ι) (fun _ => hd _) ht
  let S := Joint.Run.build ha ν (d := D ∘ ι) (fun _ => hd _) ht
  let H := R.twin S (place_le ν x m)
  have hpin := pin_place ν x hpos.le
  have q : Share H m := ⟨hpos,hpin.mass_eq⟩
  have hgr := hg q hpin hxm.2.1 (fun i hi => le_of_tendsto' (ledger_lim hv'' hx a hL i)
    (fun n => hl (ι n) i hi))
  obtain ⟨n,h⟩ := grid_transfer R S hu' hv'' hw' (fun n =>
    couple_place ha (hd _) _ _ (hp.trans_le (hw (ι n)).1)) H q hz hgr
  exact hs (ι n) h

end StableHeat.Cut
