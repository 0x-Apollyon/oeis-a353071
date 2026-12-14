/-
Copyright 2026 Aditya Manuja.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Square Lights Out: nullity modulo four (OEIS A353071)

The `n × n` Lights Out operator toggles a cell and its orthogonal neighbours inside the board.
Over `𝔽₂` it is a linear map on boards; its nullity is OEIS A159257.

OEIS A353071 records the conjecture, also stated in W. Boyles, *Most Clicks Problem in Lights
Out* (arXiv:2201.03452), that every square board of nullity `2` has side `n = 6k - 1`.

This file states that conjecture (`conjecture`) and three stronger results:
* `nullity_mod_four`: the nullity is `2 (mod 4)` exactly when `n ≡ 5 (mod 6)`, and `0 (mod 4)`
  otherwise;
* `nullity_two_mod_twelve`: nullity `2` forces `n ≡ 5 (mod 12)`;
* `nullity_mod_valuation`: with `a = v₂(n+1)`, the nullity is `2(2^a - 1)` modulo `2^(a+2)` when
  `3 ∣ n + 1`, and `0` otherwise.

`toggle` is defined with a one-based, zero-padded coordinate `extract`, so that row `i` receives
rows `i - 1` and `i + 1` and column `j` receives columns `j - 1` and `j + 1`, with zero outside
the board.
-/

@[expose] public section

open Polynomial

namespace A353071

/-- The two-element field. -/
abbrev F := ZMod 2

/-- A row of an `n × n` board. -/
abbrev Row (n : ℕ) := Fin n → F
/-- An `n × n` board, indexed by row then column. -/
abbrev Board (n : ℕ) := Fin n → Row n

/-- One-based coordinate extraction with a zero boundary. -/
def extract {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F V]
    (k : ℕ) : (Fin n → V) →ₗ[F] V :=
  if h : 0 < k ∧ k ≤ n then
    LinearMap.proj ⟨k-1, Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2⟩
  else 0

/-- Horizontal path adjacency, acting on a row of the board. -/
def adjacent (n : ℕ) : Module.End F (Row n) :=
  LinearMap.pi fun i : Fin n => extract i.val + extract (i.val+2)

/-- Toggle a cell and each in-board orthogonal neighbor. -/
def toggle (n : ℕ) : Module.End F (Board n) :=
  LinearMap.pi fun i : Fin n =>
    (1 + adjacent n).comp (LinearMap.proj i) + extract i.val + extract (i.val+2)

/-- Nullity of the `n × n` Lights Out operator: the dimension of its kernel over `𝔽₂`
(OEIS A159257). -/
noncomputable def nullity (n : ℕ) : ℕ := Module.finrank F (LinearMap.ker (toggle n))

/-- **OEIS A353071 / Boyles' conjecture.** If the `n × n` board has nullity `2`,
then `n = 6k - 1` for some `k`, i.e. `n ≡ 5 (mod 6)`. -/
theorem conjecture (n : ℕ) (hn : 0 < n) (hν : nullity n = 2) :
    n % 6 = 5 := by
  sorry

/-- Nullity modulo four for every nonempty square board. -/
theorem nullity_mod_four (n : ℕ) (hn : 0 < n) :
    nullity n % 4 = if n % 6 = 5 then 2 else 0 := by
  sorry

/-- Exact nullity two forces the stronger residue class `5` modulo `12`. -/
theorem nullity_two_mod_twelve (n : ℕ) (hn : 0 < n) (hν : nullity n = 2) :
    n % 12 = 5 := by
  sorry

/-- The sharp congruence, with `a = v₂(n+1)`. -/
theorem nullity_mod_valuation (n : ℕ) (hn : 0 < n) :
    let a := (n+1).factorization 2
    nullity n ≡ (if n%3=2 then 2*(2^a-1) else 0) [MOD 2^(a+2)] := by
  sorry

end A353071
