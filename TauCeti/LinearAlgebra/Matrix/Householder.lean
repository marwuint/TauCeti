/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection

/-!
# Householder reflectors

The matrix `Matrix.householder v` is the Householder reflector in direction `v`.
Its Hermitian, involutive and unitary identities follow from
`Matrix.unitaryGroupOf.reflection` for the identity Gram matrix.
-/

public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]

/-- The Householder matrix `I - 2 v vᴴ / (vᴴ v)`. If `vᴴ v = 0`, including for
`v = 0`, this formula gives the identity. -/
noncomputable def householder (v : n → K) : Matrix n n K :=
  1 - (2 / (star v ⬝ᵥ v)) • vecMulVec v (star v)

/-- The entries of the reflector in direction `v` are those of the identity minus
the scaled outer product of `v` with its conjugate. -/
@[simp]
theorem householder_apply (v : n → K) (i j : n) :
    householder v i j = (1 : Matrix n n K) i j - (2 / (star v ⬝ᵥ v)) * (v i * star (v j)) := by
  rw [householder]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]

/-- The underlying matrix of the identity-form reflection is `householder v`. -/
theorem householder_eq_reflection (v : n → K) :
    householder v =
      ((unitaryGroupOf.reflection (isHermitian_one (n := n) (α := K)) v : GL n K) :
        Matrix n n K) := by
  ext i j
  simp only [unitaryGroupOf.val_reflection, one_mulVec, vecMul_one, householder_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]

/-- A Householder reflector is Hermitian. -/
@[simp]
theorem householder_conjTranspose (v : n → K) : (householder v)ᴴ = householder v := by
  let g := unitaryGroupOf.reflection (isHermitian_one (n := n) (α := K)) v
  have hg : ((g : GL n K) : Matrix n n K) = householder v := householder_eq_reflection v |>.symm
  have hsqg : g * g = 1 := unitaryGroupOf.reflection_mul_reflection _ _
  have hsq : householder v * householder v = 1 := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_one, GeneralLinearGroup.coe_mul,
      GeneralLinearGroup.coe_one, hg] using
      congrArg (fun u : unitaryGroupOf (1 : Matrix n n K) ↦ ((u : GL n K) : Matrix n n K)) hsqg
  have hunit : (householder v)ᴴ * householder v = 1 := by
    simpa only [hg, one_mul] using unitaryGroupOf.conjTranspose_mul_mul_cancel g
  calc
    (householder v)ᴴ = (householder v)ᴴ * (householder v * householder v) := by rw [hsq, mul_one]
    _ = householder v := by rw [← mul_assoc, hunit, one_mul]

/-- A Householder reflector squares to the identity. -/
@[simp]
theorem householder_mul_self (v : n → K) : householder v * householder v = 1 := by
  let _g := unitaryGroupOf.reflection (isHermitian_one (n := n) (α := K)) v
  simpa only [Subgroup.coe_mul, Subgroup.coe_one, GeneralLinearGroup.coe_mul,
    GeneralLinearGroup.coe_one, householder_eq_reflection] using
    congrArg (fun u : unitaryGroupOf (1 : Matrix n n K) ↦ ((u : GL n K) : Matrix n n K))
      (unitaryGroupOf.reflection_mul_reflection _ _)

/-- A Householder reflector is unitary. -/
theorem householder_mem_unitary (v : n → K) : householder v ∈ unitary (Matrix n n K) := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, householder_conjTranspose,
    householder_mul_self]
end Matrix
