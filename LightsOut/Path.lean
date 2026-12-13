module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.List.Count
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.List.Enum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section

namespace LightsOut
open Polynomial

abbrev F := ZMod 2

/-- Path polynomials in characteristic two. -/
noncomputable def path {K : Type*} [CommRing K] : ℕ → K[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * path (n+1) + path n

@[simp] theorem path_zero {K : Type*} [CommRing K] : path (K := K) 0 = 1 := rfl
@[simp] theorem path_one {K : Type*} [CommRing K] : path (K := K) 1 = X := rfl
theorem path_step {K : Type*} [CommRing K] (n : ℕ) :
    path (K := K) (n+2) = X * path (n+1) + path n := rfl

theorem path_monic_degree {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) :
    (path (K := K) n).Monic ∧ (path (K := K) n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [path_step]
    have hm := monic_X.mul h₁.1
    have hd : (X * path (K := K) (n+1)).natDegree = n+2 := by
      rw [natDegree_mul monic_X.ne_zero h₁.1.ne_zero, natDegree_X, h₁.2]; omega
    have hl : (path (K := K) n).degree < ((X : K[X]) * path (n+1)).degree := by
      rw [degree_eq_natDegree h₀.1.ne_zero, degree_eq_natDegree hm.ne_zero, h₀.2, hd]
      exact_mod_cast (show n < n+2 by omega)
    exact ⟨hm.add_of_left hl, (natDegree_add_eq_left_of_degree_lt hl).trans hd⟩

@[simp] theorem path_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (n : ℕ) : (path (K := K) n).map f = path (K := L) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ => simp [path_step n, h₀, h₁]

section CharTwo
variable {K : Type*} [CommRing K] [CharP K 2]

/-- Simultaneous doubling avoids a negative-index boundary convention. -/
theorem path_double (j : ℕ) :
    path (K := K) (2*j) = (path j + if j = 0 then 0 else path (j-1))^2 ∧
    path (K := K) (2*j+1) = X * path j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : 2*(j+1) = 2*j+2 := by omega
    have h₁ : 2*j+2+1 = (2*j+1)+2 := by omega
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [h₀, h₁, path_step (2*j), path_step (2*j+1), path_step (2*j), ih.2, ih.1]
    have he : path (K := K) (j+1) =
        X * path j + (if j = 0 then 0 else path (j-1)) := by
      cases j with
      | zero => simp
      | succ j => simp [show j+1+1 = j+2 by omega, path_step]
    rw [he]
    constructor <;> (ring_nf; simp only [show (2 : K[X]) = 0 by exact CharP.cast_eq_zero _ 2,
      mul_zero, add_zero, zero_add])

omit [CharP K 2] in
theorem path_eval_zero (n : ℕ) :
    (path (K := K) n).eval 0 = if n % 2 = 0 then 1 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ _ =>
    simpa [path_step n, show (n+2)%2 = n%2 by omega] using h₀

theorem path_eval_one (n : ℕ) :
    (path (K := K) n).eval 1 = if n % 3 = 2 then 0 else 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [path_step, eval_add, eval_mul, eval_X, one_mul, h₀, h₁]
    have htwo : (1 : K) + 1 = 0 := by
      rw [← Nat.cast_one (R := K), ← Nat.cast_add]
      exact CharP.cast_eq_zero K 2
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
    all_goals
      have h' : (n+1)%3 = (n%3+1)%3 := by omega
      have h'' : (n+2)%3 = (n%3+2)%3 := by omega
      simp [h', h'', h, htwo]

theorem path_factor (a j : ℕ) :
    path (K := K) (2^a * (2*j+1) - 1) =
      X^(2^a-1) * ((path j + if j = 0 then 0 else path (j-1)) : K[X])^(2^(a+1)) := by
  induction a with
  | zero =>
    simpa [show 2 ^ 0 * (2*j+1) - 1 = 2*j by omega] using (path_double (K := K) j).1
  | succ a ih =>
    have hp : 0 < 2^a := by positivity
    have hq : 0 < 2^a * (2*j+1) := by positivity
    rw [show 2^(a+1) * (2*j+1) - 1 = 2*(2^a*(2*j+1)-1)+1 by rw [pow_succ, show (2^a*2)*(2*j+1)=2*(2^a*(2*j+1)) by ring]; omega,
      (path_double _).2, ih, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
    congr 2
    · rw [pow_succ]; omega

end CharTwo
end LightsOut
