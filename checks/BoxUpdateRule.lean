import checks.TableChecksEveryStep

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
variable {a w : ℝ} {A W : ℤ} {b : Bool} {k n : ℕ} {Y D Z : Box}

namespace I

/-- Outward padding in integer units is the floor of one eighth the
width plus the constant in the manuscript. -/
theorem enlargement (e : I) (h : e.lo ≤ e.hi) :
    let δ := e.lo-e.enlarge.lo
    e.enlarge.hi-e.hi = δ ∧ 10^40 ≤ δ ∧
    8*(δ-10^40) ≤ e.hi-e.lo ∧ e.hi-e.lo < 8*(δ-10^40+1) ∧
    e.fits e.enlarge = true := by
  simp only [fits,enlarge,Bool.and_eq_true]
  refine ⟨by omega,by omega,by omega,by omega,decide_eq_true ?_,decide_eq_true ?_⟩ <;> omega

lemma hull_left (e f : I) (h : e.lo ≤ e.hi) :
    e.fits (e.hull f).enlarge = true := by
  have hi : (e.hull f).lo ≤ (e.hull f).hi :=
    (min_le_left _ _).trans (h.trans (le_max_left _ _))
  have he := (enlargement _ hi).2.2.2.2
  simp only [fits,hull,Bool.and_eq_true] at he ⊢
  exact ⟨decide_eq_true ((of_decide_eq_true he.1).trans_le (min_le_left _ _)),
    decide_eq_true (lt_of_le_of_lt (le_max_left _ _) (of_decide_eq_true he.2))⟩

theorem update_rule (e f : I) (h : e.lo ≤ e.hi) :
    e.fits (e.update f) = true ∧
    (e.fits f = true → e.update f = f) ∧
    (e.fits f = false → e.update f = (e.hull f).enlarge) := by
  cases hk : e.fits f with
  | true => simp [update,hk]
  | false => simp [update,hk,hull_left e f h]

end I

theorem update_coordinate (d y : Box) (i : Fin 4) (h : (d.get i).lo ≤ (d.get i).hi) :
    let updated := (Box.zip I.update d y).get i
    (d.get i).fits updated = true ∧
    ((d.get i).fits (y.get i) = true → updated = y.get i) ∧
    ((d.get i).fits (y.get i) = false → updated = ((d.get i).hull (y.get i)).enlarge) := by
  have t := I.update_rule (d.get i) (y.get i) h
  fin_cases i <;> exact t

end StableHeat.Cert

#print axioms StableHeat.Cert.I.enlargement
#print axioms StableHeat.Cert.I.hull_left
#print axioms StableHeat.Cert.I.update_rule
#print axioms StableHeat.Cert.update_coordinate
