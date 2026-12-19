import checks.SimultaneousRanks

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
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

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

def oneEvent (a : ℝ) (j i : ℕ) (A : Set Outcome) (c : Coins) (p : Mark) : Set World :=
  {w | atRank a j i w p ∧ (mark a w p,c) ∈ A}

lemma one_past (hA : Trace a j i A) (c p) :
    MeasurableSet[flow a p.1] (oneEvent a j i A c p) := by
  refine ⟨(matRank a j i measurable_id' measurable_const).inter
    (hA.meas.preimage ((madd (intensity a) measurable_id' measurable_const).prodMk measurable_const)),?_⟩
  intro w r hr
  simp only [oneEvent,mem_ofPred_eq,atRank,index_insert a j _ hr.le,mark_comm a w r p]
  refine and_congr_right fun he => ?_
  have ht : atRankTime a j i (mark a w p,c) ≤ p.1 := by
    rw [← WithTop.coe_le_coe,clock_coe]
    exact clock_insert ((atRank_current ..).mpr he) c
  exact hA.after _ r (ht.trans_lt hr)

variable {R : Coins → World → Mark → ℝ≥0∞}

theorem insertion_one (ha : a ∈ Ioo (1:ℝ) 2) (hA : MeasurableSet A)
    (hx : Measurable X) (hr : ∀ c, Measurable (uncurry (R c)))
    (he : ∀ o : Outcome, ENNReal.ofReal (X o) =
      flag (occurs a j i o.1) * R o.2 o.1 (pick a j i o.1)) :
    (∫⁻ o in A, ENNReal.ofReal (X o) ∂sample a) =
      ∫⁻ c, ∫⁻ p, onArrival a p (oneEvent a j i A c p) (R c) ∂intensity a ∂coins := by
  have hm : Measurable (fun o => flag (o ∈ A) * ENNReal.ofReal (X o)) :=
    (mflag (I := fun o => o ∈ A) hA).mul hx.ennreal_ofReal
  have hv := flag_set (sample a) (I := fun o => o ∈ A) hA (fun o => ENNReal.ofReal (X o))
  simp only [ofPred_mem_eq] at hv
  rw [← hv,Randomized.sample,lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr fun c => ?_
  let G := fun (w : World) (p : Mark) => flag ((w,c) ∈ A) * R c w p
  have hg : Measurable (uncurry G) :=
    (mflag (I := fun z : World × Mark => (z.1,c) ∈ A)
      (hA.preimage (measurable_fst.prodMk measurable_const))).mul (hr c)
  refine Eq.trans ?_ ((pick_integral ha j i hg).trans ?_)
  · rw [← flag_set _ (moccurs ..)]
    refine lintegral_congr fun w => ?_
    rw [he]
    exact mul_left_comm _ _ _
  refine lintegral_congr fun p => lintegral_congr fun w => ?_
  unfold G
  rw [← mul_assoc,← flag_and]
  rfl

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.one_past
#print axioms StableHeat.Cut.Ranked.insertion_one

