module

public import Mathlib.Data.Nat.Init
public import Mathlib.Algebra.GroupWithZero.Nat

/-! Use the same canonical proofs for the two coordinate indices and numeral
two in every file. Otherwise Lean can assign different module-local helper
names to these proofs in a single statement file and a split development. -/

namespace SingleResidueQuartic

@[expose] public noncomputable section

scoped instance (priority := high) two_ne_zero : NeZero 2 := inferInstance
scoped instance (priority := high) two_at_least_two : Nat.AtLeastTwo 2 := inferInstance

end
end SingleResidueQuartic
