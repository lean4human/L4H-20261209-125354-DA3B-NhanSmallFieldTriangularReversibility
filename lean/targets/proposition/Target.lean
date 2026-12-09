import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.Defs

/-- The entries above the diagonal vanish in the standard basis of the direct sum. -/
def nhanLowerTriangular {F : Type} [Field F] (T : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F)) : Prop :=
  ∀ i j : ℕ, i < j → T (Finsupp.single j 1) i = 0

/-- The existence assertion of Theorem A over a specified field, with unrestricted period. -/
def nhanTriangularReversibility (F : Type) [Field F] : Prop :=
  ∃ A P : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F),
    nhanLowerTriangular A ∧
    (∀ j : ℕ, A (Finsupp.single j 1) j = 1) ∧
    nhanLowerTriangular P ∧
    P * A * P⁻¹ = A⁻¹ ∧
    ¬ ∃ S T : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F), S * S = 1 ∧ T * T = 1 ∧ A = S * T

/-- Nhan, arXiv:2611.31887v1, §1, p. 2, the two fields left open after Theorem A. -/
def wishpool_target_prop : Prop :=
  nhanTriangularReversibility (ZMod 2) ∧ nhanTriangularReversibility (ZMod 3)
