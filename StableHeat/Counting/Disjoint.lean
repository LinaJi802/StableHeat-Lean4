import StableHeat.Counting.CountLaw

/-! The counts of a disjoint family of finite-intensity sets are mutually independent. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud
variable {E : Type*} [MeasurableSpace E] {ξ : Measure E} [SigmaFinite ξ]
  {G : Set E} {H : Set (Config E)}

lemma count_fixed (hG : MeasurableSet G) (hf : ξ G < ∞)
    (hH : MeasurableSet H) (hi : Fixed ξ G H) {F : Set ℝ≥0∞} (hF : MeasurableSet F) :
    prob ξ ((fun ω => N ω G) ⁻¹' F ∩ H) =
      prob ξ ((fun ω => N ω G) ⁻¹' F) * prob ξ H := by
  have he := congrArg (fun μ : Measure ℝ≥0∞ => μ F) (count_map hG hf hH hi)
  rw [Measure.map_apply (mN_eval hG) hF,Measure.restrict_apply ((mN_eval hG) hF),
    smul_apply,smul_eq_mul,← marginal hG hf,Measure.map_apply (mN_eval hG) hF,mul_comm] at he
  exact he

lemma independent (C : ι → Set E) (hm : ∀ i, MeasurableSet (C i))
    (hf : ∀ i, ξ (C i) < ∞) (hd : Pairwise (Disjoint on C)) :
    iIndepFun (fun i ω => N ω (C i)) (prob ξ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S D hD
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS (j) (hj : j ∈ S) := hD j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih hS]
    let F (j) := (fun ω => N ω (C j)) ⁻¹' D j
    have hm' : MeasurableSet (⋂ j ∈ S, F j) :=
      MeasurableSet.biInter S.countable_toSet (fun j hj => mN_eval (hm j) (hS j hj))
    apply count_fixed (hm i) (hf i) hm' _ (hD _ (Finset.mem_insert_self ..))
    filter_upwards with ω x hx
    simp only [mem_iInter,F,mem_preimage]
    have he (j) (hj : j ∈ S) : N (add ξ ω x) (C j) = N ω (C j) := by
      have hn : x ∉ C j := disjoint_left.mp (hd (fun h : i = j => hi (h.symm ▸ hj))) hx
      rw [add_N,add_apply,Measure.dirac_apply' _ (hm _),indicator_of_notMem hn,add_zero]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]

lemma joint [Fintype ι] (C : ι → Set E) (hm : ∀ i, MeasurableSet (C i))
    (hf : ∀ i, ξ (C i) < ∞) (hd : Pairwise (Disjoint on C)) :
    (prob ξ).map (fun ω i => N ω (C i)) = Measure.pi (fun i => poisson (ξ (C i))) := by
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (mN_eval (hm i)).aemeasurable)).mp (independent C hm hf hd)
  exact he.trans (congrArg Measure.pi (funext fun i => marginal (hm i) (hf i)))

end StableHeat.Counting

