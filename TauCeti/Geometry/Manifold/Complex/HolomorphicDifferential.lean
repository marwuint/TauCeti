/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic

/-!
# The one-variable holomorphic differential test

`complexLinearMap_iff_map_I_eq_I_smul_map_one` uses `Complex.basisOneI` to test whether a
real-linear map is the restriction of the complex-linear map determined by its value at `1`.
`hasFDerivAt_complex_iff_derivative_map_I_eq_I_smul_map_one` applies the test to a real
Fréchet derivative via `HasFDerivAt.restrictScalars` and `hasFDerivAt_of_restrictScalars`.
This applies in particular at interior points of a real `C¹` map.
-/

public section

namespace TauCeti

/-- A real-linear map `L` out of `ℂ` is the restriction of the complex-linear map
`z ↦ z • L 1` exactly when `L I = I • L 1`. -/
theorem complexLinearMap_iff_map_I_eq_I_smul_map_one
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (L : ℂ →ₗ[ℝ] E) :
    (LinearMap.toSpanSingleton ℂ E (L 1)).restrictScalars ℝ = L ↔
      L Complex.I = Complex.I • L 1 := by
  constructor
  · intro h
    exact (DFunLike.congr_fun h Complex.I).symm
  · intro h
    apply Complex.basisOneI.ext
    intro i
    fin_cases i
    · simp [Complex.coe_basisOneI]
    · simpa [Complex.coe_basisOneI] using h.symm

/-- Given a real Fréchet derivative `A` at `z`, the map `w ↦ w • A 1` is a complex Fréchet
derivative at `z` exactly when `A I = I • A 1`. -/
theorem hasFDerivAt_complex_iff_derivative_map_I_eq_I_smul_map_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {A : ℂ →L[ℝ] E} {z : ℂ} (h : HasFDerivAt f A z) :
    HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ (A 1)) z ↔
      A Complex.I = Complex.I • A 1 := by
  have hEq : (ContinuousLinearMap.toSpanSingleton ℂ (A 1)).restrictScalars ℝ = A ↔
      A Complex.I = Complex.I • A 1 := by
    exact ContinuousLinearMap.coe_inj.symm.trans
      (complexLinearMap_iff_map_I_eq_I_smul_map_one A.toLinearMap)
  exact ⟨fun hC ↦ hEq.mp ((hC.restrictScalars ℝ).fderiv.symm.trans h.fderiv),
    fun hI ↦ hasFDerivAt_of_restrictScalars ℝ h (hEq.mpr hI)⟩

end TauCeti
