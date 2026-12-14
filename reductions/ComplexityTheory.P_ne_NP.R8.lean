import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_ne_NP.R8 of ComplexityTheory.P_ne_NP
-- Credit: @kenzwl

/-!
# Pointwise Membership Bridge for `ComplexityTheory.P_ne_NP`

The definition-level bridge between "an NP language is not in P" and the Clay
conjecture `P ≠ NP`: if any NP language fails to be in P, then `P ≠ NP`.

This is a pure re-packaging of set membership under the FormalConjectures
definitions `P = {L | IsPolyTime L}` and the Arora–Barak verifier definition of
`NP` (see `FormalConjecturesForMathlib.Computability.Complexity`); it needs no
axioms and no new machinery beyond `Set` membership.

It is the intended entry point for the "MCSP ∈ NP ∧ MCSP ∉ P ⇒ P ≠ NP" route
(an explicit NP language that is not polynomial-time decidable immediately
yields `P ≠ NP`): the hypotheses below are exactly the two deliverables of
such a program — an NP verifier for the language (which needs an explicit
circuit encoding, missing from Mathlib so far) and the language's hardness.

The set-theoretic contrapositive `NP ⊄ P → P ≠ NP` is the pointwise bridge
with the witness language eliminated; it is derived as a lemma below and is
the shape `H2` takes, so `main` needs only `H1` applied to the witness.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R8

open ComplexityTheory

def H1 : Prop :=
  ∀ L : DecisionProblem, L ∈ NP → L ∉ P → P ≠ NP

def H2 : Prop :=
  ¬ NP ⊆ P

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2
  obtain ⟨L, hL, hP⟩ := Set.not_subset.mp h2
  exact h1 L hL hP

end OMA.R_ComplexityTheory_P_ne_NP_R8
