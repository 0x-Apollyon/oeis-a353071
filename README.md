# Square Lights Out: nullity modulo four (OEIS A353071)

A Lean 4 / Mathlib proof that, for every square Lights Out board of side `n ≥ 1`, the nullity is
`2 (mod 4)` exactly when `n ≡ 5 (mod 6)` and `0 (mod 4)` otherwise. In particular, nullity `2`
forces `n = 6k - 1`. That is the conjecture recorded in [OEIS A353071](https://oeis.org/A353071)
and stated by W. Boyles, *Most Clicks Problem in Lights Out*
([arXiv:2201.03452](https://arxiv.org/abs/2201.03452)). The maximum-click formulas in A353071 are
not addressed.

## Statements (`Challenge.lean`, namespace `A353071`)

The operator `toggle n` acts on boards `Fin n → Fin n → 𝔽₂`; each cell receives itself and its
orthogonal neighbours inside the board. `nullity n` is the dimension of its kernel (OEIS A159257).

| Theorem | Statement |
|---|---|
| `conjecture` | `0 < n → nullity n = 2 → n % 6 = 5` |
| `nullity_mod_four` | `0 < n → nullity n % 4 = if n % 6 = 5 then 2 else 0` |
| `nullity_two_mod_twelve` | `0 < n → nullity n = 2 → n % 12 = 5` |
| `nullity_mod_valuation` | with `a = v₂(n+1)`: `nullity n ≡ (if n % 3 = 2 then 2(2^a − 1) else 0) [MOD 2^(a+2)]` |

`Solution.lean` repeats the definitions word for word and takes each theorem from the library in
`LightsOut/`. `comparator.json` checks all four statements.

## Proof

Write `Pₖ` for the path polynomials over a ring of characteristic 2: `P₀ = 1`, `P₁ = X`,
`Pₖ₊₂ = X·Pₖ₊₁ + Pₖ` (`LightsOut/Path.lean`).

1. **Light chasing** (`Board.lean`). A kernel board is determined by its first row: row `k + 1` is
   `Pₖ(1 + A)` applied to the first row, where `A` is horizontal adjacency on a row. The kernel of
   `toggle n` is therefore isomorphic to the kernel of `Pₙ(1 + A)` on a single row
   (`rowKernelEquiv`).
2. **Gcd formula** (`Dimension.lean`). Using `P₀, …, Pₙ₋₁` as a basis of `𝔽₂[X]/(Pₙ)`, the row
   action of `A` becomes multiplication by the residue of `X`. So the kernel above is the kernel of
   multiplication by `Pₙ(X + 1)` on `𝔽₂[X]/(Pₙ)`. By rank–nullity and Bézout,
   `nullity n = deg gcd(Pₙ(X), Pₙ(X + 1))` (`nullity_eq_gcd`). This is Sutner's formula, here
   proved from the definition of the board.
3. **Doubling** (`Path.lean`). In characteristic 2, `P₂ⱼ = (Pⱼ + Pⱼ₋₁)²` and `P₂ⱼ₊₁ = X·Pⱼ²`.
   Iterating gives, for `n + 1 = 2^a(2j + 1)`, the factorisation `Pₙ = X^e · q^d` with
   `e = 2^a − 1`, `d = 2^(a+1)`, `q² = P₂ⱼ` and `q(0) ≠ 0` (`path_factor`). Also `Pₙ(0) = 0` exactly
   when `n` is odd, and `Pₙ(1) = 0` exactly when `n ≡ 2 (mod 3)`.
4. **Root pairing** (`Roots.lean`). Work over an algebraically closed field of characteristic 2,
   and let `g = gcd(p, p(X + 1))` with `p = Pₙ`. At every point `x`, the multiplicity of `g` is
   `min(mult_p(x), mult_p(x + 1))`, so it is unchanged under `x ↦ x + 1`. This map pairs points
   with no fixed points.
   - Away from `0` and `1`, `mult_p(x) = d · mult_q(x)` is a multiple of `d`. Each pair `{x, x + 1}`
     therefore contributes a multiple of `2d = 2^(a+2)` to `deg g`.
   - At the pair `{0, 1}`: `mult_p(0) = e`, while `mult_p(1)` is `0` or at least `d > e`. So
     `mult_g(0) = mult_g(1) = e` if `Pₙ(1) = 0`, that is if `n ≡ 2 (mod 3)`, and `0` otherwise.

   Summing gives `deg g ≡ (if n ≡ 2 (mod 3) then 2e else 0) (mod 2^(a+2))`. The same count gives
   the exact identity `deg g = 2^a · deg gcd(P₂ⱼ, P₂ⱼ(X + 1)) + (that correction)`
   (`gcd_degree_factor_and_mod`).
5. **Back to `𝔽₂`** (`Main.lean`). The degree of a gcd does not change under field extension, so
   the identities hold for `𝔽₂` and give `nullity_mod_power` and `nullity_factor`.
6. **Consequences** (`Main.lean`).
   - Modulo 4: if `a = 0` (`n` even), the nullity is `0 (mod 4)`. If `a ≥ 1`, then
     `2(2^a − 1) ≡ 2 (mod 4)`, so the nullity is `2 (mod 4)` exactly when `n` is odd and
     `n ≡ 2 (mod 3)`, that is `n ≡ 5 (mod 6)`.
   - If the nullity is exactly 2, then `n ≡ 2 (mod 3)` and `2 ≡ 2(2^a − 1) (mod 2^(a+2))`. This
     forces `a = 1`, hence `n ≡ 5 (mod 12)`.

## Relation to earlier work

For odd `n`, step 4's exact identity is the unrolled form of W. Boyles, *Resolution to Sutner's
Conjecture* ([arXiv:2202.09878](https://arxiv.org/abs/2202.09878)), Theorems 3.1 and 4.1:
`d(2m + 1) = 2d(m) + δ(m)`, with `δ(m) = 2` exactly when `3 ∣ m + 1`. Together with the evenness of
the nullity, those theorems already rule out nullity 2 for odd `n ≢ 5 (mod 12)`. They say nothing
about even `n`. The even case, through the pairing argument in step 4, and the congruence modulo
`2^(a+2)` are the additional content here. No claim of priority is made: a full literature search
and contact with the source author are pending.

## Provenance and review

The informal root-pairing proof and the Lean development were produced by the AI model
GPT-6.3 Astra at the direction of Aditya Manuja. The conversion to Lean's module system, this
packaging and the numerical cross-check were done with Claude Opus 5.5. The Lean proof is
machine-checked. The four statements were cross-checked by computing the nullity directly, by
light chasing and Gaussian elimination over `𝔽₂`, for `n = 1, …, 400`. No independent human
review of the proof has been carried out.

## Building

```
lake exe cache get
lake build
```

## Licence

Apache-2.0 (see `LICENSE`).
