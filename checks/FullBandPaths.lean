import checks.JointProbability
import StableHeat.Two.Second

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

lemma positive_time (hp : eligible a j p) : 0 < p.1 :=
  zero_lt_one.trans_le (box_time hp.1).1

lemma positive_jump (hp : eligible a j p) : 0 < p.2.2 := hp.2.elim And.left And.left

lemma full_size (ha : 0 < a) (hp : eligible a j p) :
    0 < low a j p.2.2 ∧ low a j p.2.2 ≤ high a j p.2.2 := by
  obtain ⟨h₁,_,h₂⟩ := Randomized.sizes ha hp.2
  exact ⟨(radius_pos ..).trans_le h₁,sub_nonneg.mp
    ((mul_pos (fullGap_pos ha) (radius_pos ..)).le.trans h₂)⟩

lemma full_pair (ha : 0 < a) (hp : eligible a j p) :
    hiPoint a j (mate a j p) = hiPoint a j p ∧ loPoint a j (mate a j p) = loPoint a j p ∧
    (p = hiPoint a j p ∧ mate a j p = loPoint a j p ∨
      p = loPoint a j p ∧ mate a j p = hiPoint a j p) := by
  obtain ⟨_,_,h₂,h₃,h₄⟩ := Randomized.flip_pair ha hp.2
  have he (z w : ℝ) (h : z = w) : ((p.1,p.2.1,z) : Mark) = (p.1,p.2.1,w) := by rw [h]
  refine ⟨he _ _ h₂,he _ _ h₃,?_⟩
  exact h₄.imp (fun h => ⟨he _ _ h.1,he _ _ h.2⟩) (fun h => ⟨he _ _ h.1,he _ _ h.2⟩)

lemma full_ae_swap (ha : a ∈ Ioo (1:ℝ) 2) (j)
    {P : Mark → Prop} (h : ∀ᵐ p ∂intensity a, P p) :
    ∀ᵐ p ∂intensity a, eligible a j p → P (mate a j p) := by
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hf : Measurable fun p => flag (p ∈ S) := mflag (I := fun p => p ∈ S) hm
  have he := mate_integral ha j hf
  have hi : (∫⁻ p, flag (eligible a j p)*flag (p ∈ S) ∂intensity a) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (lintegral_zero ..)
    filter_upwards [ae_iff.mpr (show intensity a {p | ¬ p ∉ S} = 0 by simpa)] with p hp
    rw [no hp,mul_zero]
  have hg := (mflag (meligible a j measurable_id')).mul (hf.comp (mmate a j))
  filter_upwards [(lintegral_eq_zero_iff hg).mp (he.trans hi)] with p hp hv
  by_contra hn
  change flag (eligible a j p)*flag (mate a j p ∈ S) = 0 at hp
  rw [yes hv,yes (hs hn),one_mul] at hp
  exact one_ne_zero hp

lemma full_alternatives (ha : a ∈ Ioo (1:ℝ) 2) (j)
    {A : World → Prop} (h : ∀ᵐ ω ∂base a, A ω) :
    ∀ᵐ p ∂intensity a, eligible a j p → ∀ᵐ ω ∂base a, Alternatives a j A ω p := by
  filter_upwards [ae_insert h,full_ae_swap ha j (ae_insert h)] with p hp hq hv
  filter_upwards [hp,hq hv] with ω h₁ h₂
  refine ⟨h₁,?_⟩
  rcases (full_pair (zero_lt_one.trans ha.1) hv).2.2 with ⟨he,he'⟩|⟨he,he'⟩
  · rw [he] at h₁
    rw [he'] at h₂
    exact ⟨h₁,h₂⟩
  rw [he] at h₁
  rw [he'] at h₂
  exact ⟨h₂,h₁⟩

lemma full_order (ha : 0 < a) (hd : 0 ≤ d) (hp : eligible a j p)
    (h₁ : Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Good a d μ (mark a ω (loPoint a j p))) (r) :
    Ordered (curve a d μ j ω p r) :=
  state_mark_order ha hd (full_size ha hp).2 h₂ h₁ _

lemma full_start (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hp : eligible a j p) :
    ∀ᵐ ω ∂base a, ∀ r, 0 ≤ r →
      curve a d μ j ω p r = evolve a d (Selection.seed a d μ j ω p) r (future a p.1 ω) := by
  obtain ⟨h₁,h₂⟩ := full_size (zero_lt_one.trans ha.1) hp
  filter_upwards [post_jump (p := hiPoint a j p) ha hd μ (positive_time (p := p) hp) (h₁.le.trans h₂),
    post_jump (p := loPoint a j p) ha hd μ (positive_time (p := p) hp) h₁.le] with ω R R' r hr
  exact Prod.ext (R.state_eq hr) (R'.state_eq hr)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.full_alternatives
#print axioms StableHeat.Cut.Concentration.full_order
#print axioms StableHeat.Cut.Concentration.full_start

