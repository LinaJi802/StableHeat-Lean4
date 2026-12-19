import checks.NoisePrefix

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


local notation "Q₀" => shifted P X Y m₀
variable (W : Share H m₀)

include W

lemma screen_prefix (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ)
    (hb : ∀ i ≤ J, Mix.ledger a L ξ i η ≤ δ*i+C) :
    Likely Q₀ (1/50) (fun w => ∀ i ≤ J, ∑ j ∈ Finset.range i,
      (1-bg Y a L (epoch J (j+1)) (grid (j+1)) ξ w) ≤
      (2*δ + L^(a-1))*i+C+cushion δ) := by
  let _ := W.prob
  have he := lower_prefix W (J := J) (ξ := ξ) hd hL hl
  refine he.lift ?_
  have hr := ae_all_iff.mpr fun j => ae_all_iff.mpr fun (hj : j < J) =>
    screen_expense W (ξ := ξ) hL hj
  filter_upwards [hr] with w hw hg i hi
  refine (Finset.sum_le_sum (s := Finset.range i) (fun j hj =>
    hw j ((Finset.mem_range.mp hj).trans_le hi))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hx := hb i hi
  unfold Mix.ledger at hx
  linarith only [hx,hg i hi]

theorem sum_deficits (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ)
    (hb : ∀ i ≤ J, Mix.ledger a L ξ i η ≤ δ*i+C) :
    1-1/50 ≤ (Q₀).real {w | ∀ i ≤ J, ∑ j ∈ Finset.range i,
      (1-exp (-L * scaleBackground Y a ξ J (j+1) w)) ≤
      (2*δ + L^(1/p a))*i+C+cushion δ} := by
  let _ := W.prob
  simpa only [p,one_div,inv_inv,terminal_formula] using (screen_prefix W hd hL hl hb).lower

lemma bg_prefix (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ)
    (hb : ∀ i ≤ J, Mix.ledger a L ξ i η ≤ δ*i+C) :
    Likely Q₀ (1/50) (fun w => ∀ i ≤ J, ∑ j ∈ Finset.range i,
      (1-bg Y a L (epoch J (j+1)) (grid (j+1)) ξ w) ≤ 3*δ*i+C+cushion δ) := by
  let _ := W.prob
  refine (screen_prefix W hd hL hl hb).mono fun w hw i hi => (hw i hi).trans ?_
  gcongr
  linarith only [hl,hd.1]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.screen_prefix
#print axioms StableHeat.Growth.Dyadic.sum_deficits
#print axioms StableHeat.Growth.Dyadic.bg_prefix

