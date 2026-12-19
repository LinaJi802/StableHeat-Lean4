import checks.CertifiedSlabs
import StableHeat.Cert.Kernel

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
open scoped ENNReal NNReal

/-- The uncut four-coordinate ODE from (2.41), with genuine two-sided
derivatives even at the endpoints of the reported interval. -/
def ShootingEquation (a w₀ : ℝ) (y : ℝ → Vec) : Prop :=
  y 0 = ![w₀,0,1,0] ∧
  ∀ x ∈ Icc (0:ℝ) 10,
    let w := fun t => y t 0
    let u := fun t => y t 1
    let g := fun t => y t 2
    let v := fun t => y t 3
    HasDerivAt w ((a-1)*(u x-x)*w x) x ∧
    HasDerivAt u (1-2/(a-1)+2*w x+(x-u x)*u x) x ∧
    HasDerivAt g (v x) x ∧ HasDerivAt v (x*v x+2*(a*w x-1)*g x) x

lemma coordinate_equations {a w : ℝ} {y : ℝ → Vec} (he : y 0 = ![w,0,1,0])
    (hd : ∀ x ∈ Icc (0:ℝ) 10, HasDerivAt y (rhs a x (y x)) x) :
    ShootingEquation a w y := by
  refine ⟨he,fun x hx => ?_⟩
  have ht := hasDerivAt_pi.mp (hd x hx)
  exact ⟨ht 0,ht 1,ht 2,ht 3⟩

/-- Equations (2.41), (2.42) and all entries of Table 1, in one
assertion with no unverified input. The signs and the lower bound
refer to the same functions as the enclosures. -/
theorem table_and_interiors :
    (∃ y, ShootingEquation 1.91668358684080516 0.7974490053875741658705 y ∧
      (∀ k < 500, SlabVerified aMinus true wMinus 1.91668358684080516 y k) ∧
      y 10 1 ∈ Icc (-0.135979) (-0.135978) ∧
      y 10 2 ∈ Icc 605.868568 605.868569 ∧
      y 10 3 ∈ Icc 4790.308003 4790.308004 ∧
      (∀ x ∈ Icc (0:ℝ) 10, 0.99988 < y x 2) ∧ 99*y 10 3 > 20*y 10 2) ∧
    (∃ y, ShootingEquation 1.91668358684080517 0.79744900538757415204 y ∧
      (∀ k < 500, SlabVerified aPlus false wPlus 1.91668358684080517 y k) ∧
      y 10 1 ∈ Icc 6.144829 6.144830 ∧
      y 10 2 ∈ Icc (-110.234903) (-110.234902) ∧
      y 10 3 ∈ Icc (-2146.416345) (-2146.416344)) := by
  constructor
  · obtain ⟨y,he,hd,hb,⟨z,hz,hy⟩,hg⟩ :=
      verified_curve rep_lower rep_wMinus (b := true) (test := lowerTest) certifiedLower
    have hl : lower = 1.91668358684080516 := by norm_num [lower]
    have hw : wLo = 0.7974490053875741658705 := by norm_num [wLo]
    simp only [lowerTest,Bool.and_eq_true] at hz
    rw [← hl,← hw]
    have h₁ := real_rounded (hy 1) hz.1.1
    have h₂ := real_rounded (hy 2) hz.1.2
    have h₃ := real_rounded (hy 3) hz.2
    refine ⟨y,coordinate_equations he hd,hb,?_,?_,?_,fun t ht => ?_,?_⟩
    · norm_num at h₁ ⊢; exact h₁
    · norm_num at h₂ ⊢; exact h₂
    · norm_num at h₃ ⊢; exact h₃
    · convert hg rfl t ht using 1; norm_num
    · linarith only [h₂.2,h₃.1]
  · obtain ⟨y,he,hd,hb,⟨z,hz,hy⟩,_⟩ :=
      verified_curve rep_upper rep_wPlus (b := false) (test := upperTest) certifiedUpper
    have hl : upper = 1.91668358684080517 := by norm_num [upper]
    have hw : wHi = 0.79744900538757415204 := by norm_num [wHi]
    simp only [upperTest,Bool.and_eq_true] at hz
    rw [← hl,← hw]
    refine ⟨y,coordinate_equations he hd,hb,?_,?_,?_⟩
    · have h := real_rounded (hy 1) hz.1.1
      norm_num at h ⊢; exact h
    · have h := real_rounded (hy 2) hz.1.2
      norm_num at h ⊢; exact h
    · have h := real_rounded (hy 3) hz.2
      norm_num at h ⊢; exact h

end StableHeat.Cert

#print axioms StableHeat.Cert.coordinate_equations
#print axioms StableHeat.Cert.table_and_interiors

