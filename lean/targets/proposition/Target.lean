import Mathlib

open scoped Pointwise

/-- The normalized representatives of the ideal classes of a numerical semigroup. -/
def CasabellaIdealClasses.NormalizedIdeal (S : AddSubmonoid ℕ) :=
  {I : Set ℕ // 0 ∈ I ∧ I + (S : Set ℕ) = I}

/-- Addition of normalized representatives by pointwise set addition. -/
def CasabellaIdealClasses.add {S : AddSubmonoid ℕ}
    (I J : CasabellaIdealClasses.NormalizedIdeal S) :
    CasabellaIdealClasses.NormalizedIdeal S :=
  ⟨I.val + J.val, by
    constructor
    · simpa only [Nat.zero_add] using Set.add_mem_add I.property.1 J.property.1
    · rw [add_assoc, J.property.2]⟩

/-- Question 6.1 of Casabella, D’Anna, and García-Sánchez. The bijection
preserves addition, which also forces it to preserve the identity. -/
def wishpool_target_prop : Prop :=
  ∀ (S T : AddSubmonoid ℕ), ((S : Set ℕ)ᶜ).Finite → ((T : Set ℕ)ᶜ).Finite →
    (∃ f : CasabellaIdealClasses.NormalizedIdeal S ≃ CasabellaIdealClasses.NormalizedIdeal T,
      ∀ I J, f (CasabellaIdealClasses.add I J) = CasabellaIdealClasses.add (f I) (f J)) →
    S = T
