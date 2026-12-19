import checks.RealSecondMoment

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
variable {U : Rule} {D : Mix.Bounds}

/-- The constants in the first and second moment inequalities work
simultaneously for all grid depths and sufficiently small cutoffs. -/
theorem uniform_real_moments (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ B > 1, ∃ K > 0, ∃ H : Target, ∃ c > 0, ∃ L > 0, ∃ C > 0,
      (2+H.δ)*H.β < B ∧ Summable (fun i : ℕ => grid i^(B-(2+H.δ)*H.β)) ∧
      ∀ j ≥ 2, ∃ U : Rule, U.j = j ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
        Setup a d μ B K H U ∧
        let P := Randomized.sample a
        let S v := (countS U a d μ B K H v).toReal
        let T v := (terminalSum U a d μ B K v).toReal
        let M v := (totalMass U a d μ B K v).toReal
        let R := ∑' i : ℕ, grid i^(B-(2+H.δ)*H.β)
        Integrable S P ∧ Integrable (fun v => S v^2) P ∧ Integrable T P ∧ Integrable M P ∧
        c ≤ (∫ v, S v ∂P) ∧ (∫ v, T v ∂P) = (∫ v, M v ∂P) ∧
        (∫ v, S v^2 ∂P) ≤ (∫ v, S v ∂P) + L*R*(∫ v, T v ∂P) ∧
        (∫ v, S v ∂P) + L*R*(∫ v, T v ∂P) = (∫ v, S v ∂P) + L*R*(∫ v, M v ∂P) ∧
        (∫ v, S v ∂P) + L*R*(∫ v, M v ∂P) ≤ C := by
  obtain ⟨B,hB,K,hK,C,hC,H,D,hs⟩ := trials ha hl hμ
  have hr : H.power < B := by
    obtain ⟨_,_,_,hd⟩ := hs 2 le_rfl
    obtain ⟨_,hi,_⟩ := hd.exists
    exact hi.power
  refine ⟨B,hB,K,hK,H,lowRate H*C,mul_pos (lowRate_pos H) hC,
    pairConstant a B K H D,pairConstant_pos _ _ hK ..,
    secondRate a B K H D,secondRate_pos _ _ hK ..,hr,grid_power (sub_pos.mpr hr),fun j hj => ?_⟩
  obtain ⟨U,hj',hU,hd⟩ := hs j hj
  refine ⟨U,hj',?_⟩
  filter_upwards [hd] with d h
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := count_integrals h.1
  rw [← hU]
  exact ⟨h.1,h₁,h₂,h₃,h₄,(real_second_moment h.1 h.2).2⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.uniform_real_moments

