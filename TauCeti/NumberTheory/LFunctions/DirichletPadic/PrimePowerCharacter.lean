/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Continuous lifts of Dirichlet characters at prime-power levels

The lift `DirichletCharacter.primePowerCharacter` evaluates a character after truncation
by `PadicInt.toZModPow`. At positive levels the principal lift detects units, and the lift
is unchanged by `DirichletCharacter.changeLevel` between positive powers of the same prime.
-/

public section

open scoped Padic

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
variable {p n m : ℕ} [Fact p.Prime]

/-- Lift a character modulo `p ^ n` to a continuous map on the `p`-adic integers
by evaluating it after reduction modulo `p ^ n`. -/
noncomputable def primePowerCharacter (χ : DirichletCharacter R (p ^ n)) : C(ℤ_[p], R) where
  toFun x := χ (PadicInt.toZModPow n x)
  continuous_toFun := continuous_of_discreteTopology.comp (PadicInt.continuous_toZModPow n)

/-- The lift of `χ` at `x` is the value of `χ` on the residue of `x`. -/
@[simp]
theorem primePowerCharacter_apply (χ : DirichletCharacter R (p ^ n)) (x : ℤ_[p]) :
    χ.primePowerCharacter x = χ (PadicInt.toZModPow n x) := by rfl

/-- At exponent zero the lift is identically `1`, including at nonunits. -/
theorem primePowerCharacter_zeroLevel (χ : DirichletCharacter R (p ^ 0)) (x : ℤ_[p]) :
    χ.primePowerCharacter x = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
  have hx : PadicInt.toZModPow 0 x = 1 := Subsingleton.elim _ _
  rw [primePowerCharacter_apply, hx, map_one]

open scoped Classical in
/-- At positive exponent the principal lift is `1` on units and `0` on nonunits. -/
theorem primePowerCharacter_principal_positiveLevel (hn : 0 < n) (x : ℤ_[p]) :
    (1 : DirichletCharacter R (p ^ n)).primePowerCharacter x = if IsUnit x then 1 else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (PadicInt.toZModPow n x) ↔ IsUnit x :=
    isUnit_map_iff (PadicInt.toZModPow n) x
  rw [primePowerCharacter_apply]
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, MulChar.one_apply (hu.mpr hx)]
  · rw [ite_eq_right hx, MulChar.map_nonunit _ (hx ∘ hu.mp)]

/-- Raising the level of `χ` from one positive power of `p` to another leaves its
continuous lift unchanged. -/
@[simp]
theorem primePowerCharacter_changeLevel (χ : DirichletCharacter R (p ^ n))
    (hn : 0 < n) (h : n ≤ m) :
    (changeLevel (pow_dvd_pow p h) χ).primePowerCharacter = χ.primePowerCharacter := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(hn.trans_le h).ne'⟩
  ext x
  simp only [primePowerCharacter_apply]
  have hu : IsUnit (PadicInt.toZModPow m x) ↔ IsUnit x :=
    isUnit_map_iff (PadicInt.toZModPow m) x
  by_cases hx : IsUnit x
  · obtain ⟨a, ha⟩ := hu.mpr hx
    have hc : changeLevel (pow_dvd_pow p h) χ (PadicInt.toZModPow m x) =
        χ (ZMod.cast (PadicInt.toZModPow m x)) := by
      simpa only [ha] using χ.changeLevel_eq_cast_of_dvd (pow_dvd_pow p h) a
    exact hc.trans (congrArg χ (PadicInt.cast_toZModPow n m h x))
  · have hlo : ¬ IsUnit (PadicInt.toZModPow n x) :=
      hx ∘ (isUnit_map_iff (PadicInt.toZModPow n) x).mp
    rw [MulChar.map_nonunit _ (hx ∘ hu.mp), MulChar.map_nonunit _ hlo]

end DirichletCharacter
