import checks.MarksLimit
import checks.CountEnergy

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid

lemma sum_over_times {ν : Measure Mark} [SFinite ν] (hν : SimpleMarks ν)
    {S : Set ℝ} {J : Mark → ℝ} {D : ℝ → ℝ}
    (hat : ∀ p : Mark, p.1 ∈ S → ν {p} ≠ 0 → J p = D p.1)
    (hoff : ∀ r ∈ S, (∀ p : Mark, p.1 = r → ν {p} = 0) → D r = 0) :
    (∫⁻ p in {p : Mark | p.1 ∈ S}, ENNReal.ofReal (J p) ∂ν) =
      ∑' r : S, ENNReal.ofReal (D r) := by
  let R := {p : Mark | p.1 ∈ S ∧ ν {p} ≠ 0}
  have hd : R.Countable := by
    have hc : {p : Mark | 0 < ν {q | id q = p}}.Countable :=
      Measure.countable_meas_level_set_pos measurable_id'
    exact hc.mono fun _ hp => pos_iff_ne_zero.mpr hp.2
  have he : {p : Mark | p.1 ∈ S} =ᵐ[ν] R := by
    filter_upwards [hν] with p hp
    exact ⟨fun hu => ⟨hu,hp.2.1.trans_ne one_ne_zero⟩,fun hu => hu.1⟩
  let f : R → S := fun p => ⟨p.val.1,p.property.1⟩
  have hf : Function.Injective f := fun p q hh =>
    Subtype.ext (distinct_marks hν p.property.2 q.property.2 (congrArg Subtype.val hh))
  have hs : Function.support (fun r : S => ENNReal.ofReal (D r)) ⊆ Set.range f := by
    intro r hr
    by_contra hn
    have hz : D r = 0 := by
      apply hoff r r.property
      intro p hp
      by_contra he
      exact hn ⟨⟨p,hp.symm ▸ r.property,he⟩,Subtype.ext hp⟩
    exact hr (by simp [hz])
  rw [Measure.restrict_congr_set he,lintegral_countable _ hd,← hf.tsum_eq hs]
  refine tsum_congr fun p => ?_
  rw [(hν.atom p.property.2).2.1,mul_one,hat p p.property.1 p.property.2]

def sumJumps (E : Geometric.Ground a) (T x ε : ℝ) (X Y : SPDE.Path Ω)
    (S : Set ℝ) (w : Ω) :=
  ∑' r : S, ENNReal.ofReal (rayJump E T x ε X Y r w)

omit m in
lemma at_rest (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ)
    (hs : s < T) (he : 0 ≤ ε)
    (hx : X s w = Paper.prior X w s) (hy : Y s w = Paper.prior Y w s) :
    rayJump E T x ε X Y s w = 0 := by
  rw [ray_cost ha E x he hs]
  simp only [lifted,rayM,hx,hy,rayPrior,Geometric.gap]
  rw [mul_comm,sub_self,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_div]

theorem all_times (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ ε ≥ 0, ∀ S ⊆ Ioo (0:ℝ) T,
      (∫⁻ p in {p : Mark | p.1 ∈ S}, ENNReal.ofReal (markedD E T x ε X Y u v (w,p)) ∂N.N w) =
        sumJumps E T x ε X Y S w := by
  filter_upwards [actual_marks hx hy ha E x hT, N.simple_marks,noise_sfinite N,
      segment_off_atoms (hx.segment T) hT,segment_off_atoms (hy.segment T) hT]
    with w hm hn hf h g ε he S hS
  unfold sumJumps
  refine sum_over_times (S := S) (J := fun p => markedD E T x ε X Y u v (w,p))
    (D := fun r => rayJump E T x ε X Y r w) hn (fun p hp hp' => hm p (hS hp).2 hp' ε he) ?_
  intro r hr hk
  have hr' := Ioo_subset_Ioc_self (hS hr)
  exact at_rest ha E x (hS hr).2 he (h r hr' hk) (g r hr' hk)

end Details

end Manuscript

#print axioms Manuscript.Details.sum_over_times
#print axioms Manuscript.Details.at_rest
#print axioms Manuscript.Details.all_times

