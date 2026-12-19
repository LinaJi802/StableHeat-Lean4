import checks.RankTrace

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {V : ℚ → Set Outcome} {G : Set (Draw a)}

lemma near_trace (hV : ∀ q : ℚ, MeasurableSet[histories a q] (V q)) (j k : ℕ) :
    Trace a j k (nearRecord a j k V) := by
  refine ⟨near_meas hV j k,fun o p hp => ?_⟩
  have he := clock_mark hp
  simp only [nearRecord,mem_ofPred_eq,he]
  constructor
  · intro hh r hr
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hr hp)
    obtain ⟨z,hz,hz',hm⟩ := hh q hq
    have hq₁ := (lt_min_iff.mp hq').1
    have hq₂ := (lt_min_iff.mp hq').2
    refine ⟨z,hz,hz'.trans (by exact_mod_cast hq₁),?_⟩
    exact (((hV z).2 o.2).2 o.1 p ((Rat.cast_lt.mpr hz').trans hq₂)).mp hm
  intro hh r hr
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hr hp)
  obtain ⟨z,hz,hz',hm⟩ := hh q hq
  have hq₁ := (lt_min_iff.mp hq').1
  have hq₂ := (lt_min_iff.mp hq').2
  refine ⟨z,hz,hz'.trans (by exact_mod_cast hq₁),?_⟩
  exact (((hV z).2 o.2).2 o.1 p ((Rat.cast_lt.mpr hz').trans hq₂)).mpr hm

lemma near_eq (he : ∀ q : ℚ, (G ∩ {o | atTwo a j k o ≤ ↑(q:ℝ)}) =ᵐ[law a]
    forget (sample a) ⁻¹' V q) :
    G =ᵐ[law a] forget (sample a) ⁻¹' nearRecord a j k V := by
  filter_upwards [ae_all_iff.mpr he] with o ho
  have hm (q : ℚ) : o ∈ G ∧ atRankTime a j k (forget (sample a) o) ≤ q ↔
      forget (sample a) o ∈ V q := by
    rw [← WithTop.coe_le_coe,clock_coe]
    exact ho q
  constructor
  · intro h r hr
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
    refine ⟨q,hq,?_,(hm q).mp ⟨h,hq.le⟩⟩
    exact_mod_cast hq'
  intro h
  obtain ⟨q,hq⟩ := exists_rat_gt (atRankTime a j k (forget (sample a) o))
  obtain ⟨z,_,_,hz⟩ := h q hq
  exact ((hm z).mpr hz).1

theorem trace_exists (hG : MeasurableSet[information a j k] G) :
    ∃ E, Trace a j k E ∧ G =ᵐ[law a] forget (sample a) ⁻¹' E := by
  have hh (q : ℚ) := augment_event (sample a) (histories a) (hG.2 (q:ℝ))
  choose V hV he using hh
  exact ⟨nearRecord a j k V,near_trace hV j k,near_eq he⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.near_trace
#print axioms StableHeat.Cut.Ranked.near_eq
#print axioms StableHeat.Cut.Ranked.trace_exists

