module

public import LightsOut.Roots
public import LightsOut.Dimension

@[expose] public section


namespace LightsOut
open Polynomial
open scoped Classical

theorem gcd_map_degree {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (f : K →+* L) (p q : K[X]) :
    (EuclideanDomain.gcd p q).natDegree =
      (EuclideanDomain.gcd (p.map f) (q.map f)).natDegree := by
  rw [Polynomial.gcd_map f, Polynomial.natDegree_map]

/-- The sharp congruence, with the exponent of 2 in n+1 explicit. -/
theorem nullity_mod_power (a j : ℕ) (hn : 0 < 2^a*(2*j+1)-1) :
    let n := 2^a*(2*j+1)-1
    nullity n ≡ (if n%3=2 then 2*(2^a-1) else 0) [MOD 2^(a+2)] := by
  let n := 2^a*(2*j+1)-1
  change nullity n ≡ _ [MOD _]
  let f := algebraMap F (AlgebraicClosure F)
  rw [nullity_eq_gcd n hn, gcd_map_degree f _ _]
  simp only [path_map, map_comp, Polynomial.map_add, Polynomial.map_one, map_X]
  exact (gcd_degree_factor_and_mod (K := AlgebraicClosure F) a j).2

theorem odd_decomp (n : ℕ) : ∃ a j : ℕ, n+1 = 2^a * (2*j+1) := by
  obtain ⟨a,m,hm,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n+1) (by omega) 2 (by decide)
  exact ⟨a, m/2, h.trans (congrArg (fun x => 2^a*x) (by omega))⟩

/-- Exact reduction to the board of side u-1, where n+1=2^a u and u is odd. -/
theorem nullity_factor (a j : ℕ) (hn : 0 < 2^a*(2*j+1)-1) :
    let n := 2^a*(2*j+1)-1
    nullity n =
      2^a*(EuclideanDomain.gcd (path (K:=F) (2*j)) (shift (path (2*j)))).natDegree +
        (if n%3=2 then 2*(2^a-1) else 0) := by
  let n := 2^a*(2*j+1)-1
  change nullity n = _
  let f := algebraMap F (AlgebraicClosure F)
  rw [nullity_eq_gcd n hn]
  simp only [shift, gcd_map_degree f, path_map, map_comp, Polynomial.map_add, Polynomial.map_one, map_X]
  exact (gcd_degree_factor_and_mod (K := AlgebraicClosure F) a j).1

/-- The sharp congruence written using the two-adic valuation of n+1. -/
theorem nullity_mod_valuation (n : ℕ) (hn : 0 < n) :
    let a := (n+1).factorization 2
    nullity n ≡ (if n%3=2 then 2*(2^a-1) else 0) [MOD 2^(a+2)] := by
  obtain ⟨a,j,h⟩ := odd_decomp n
  have hv : (n+1).factorization 2 = a := by
    rw [h, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 2*j+1 by omega), add_zero]
  have he : 2^a*(2*j+1)-1=n := by omega
  have hm := nullity_mod_power a j (he.symm ▸ hn)
  simpa only [hv, he] using hm

/-- Nullity modulo four for every nonempty square board. -/
theorem nullity_mod_four (n : ℕ) (hn : 0 < n) :
    nullity n % 4 = if n%6 = 5 then 2 else 0 := by
  obtain ⟨a,j,h⟩ := odd_decomp n
  have hh : 2^a*(2*j+1)-1 = n := by omega
  have h₄ : 4 ∣ 2^(a+2) := ⟨2^a, by rw [pow_add]; ring⟩
  have hm := (nullity_mod_power a j (hh.symm ▸ hn)).of_dvd h₄
  simp only [hh, Nat.ModEq] at hm
  rw [hm]
  cases a with
  | zero =>
    simp only [pow_zero, Nat.sub_self, mul_zero, ite_self, Nat.zero_mod]
    rw [pow_zero, one_mul] at h
    rw [ite_eq_right (by omega)]
  | succ a =>
    have hpow : 0 < 2^a := by positivity
    have hodd : n%2=1 := by
      rw [pow_succ, show 2^a*2*(2*j+1) = 2*(2^a*(2*j+1)) by ring] at h
      omega
    simp only [pow_succ]
    have he : (2*(2^a*2-1))%4 = 2 := by omega
    by_cases h₃ : n%3=2
    · rw [ite_eq_left h₃, he, ite_eq_left (by omega)]
    · rw [ite_eq_right h₃, ite_eq_right (by omega), Nat.zero_mod]

/-- Exact nullity two forces the stronger residue class 5 modulo 12. -/
theorem nullity_two_mod_twelve (n : ℕ) (hn : 0 < n) (hν : nullity n = 2) :
    n%12 = 5 := by
  obtain ⟨a,j,ha⟩ := odd_decomp n
  have hn' : 2^a*(2*j+1)-1 = n := by omega
  have hc := nullity_mod_power a j (hn'.symm ▸ hn)
  simp only [hn', hν, Nat.ModEq] at hc
  have h₃ : n%3=2 := by
    have h₆ := nullity_mod_four n hn
    rw [hν] at h₆
    by_contra hh
    rw [ite_eq_right (by omega)] at h₆
    contradiction
  rw [ite_eq_left h₃] at hc
  have hp : 0 < 2^a := by positivity
  rw [pow_add] at hc
  have hsmall : 2*(2^a-1) < 2^a*2^2 := by omega
  have ht : 2 < 2^a*2^2 := by omega
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hsmall] at hc
  have ha' : a=1 := by
    cases a with
    | zero => simp at hc
    | succ a =>
      cases a with
      | zero => rfl
      | succ a =>
        rw [pow_succ, pow_succ] at hc
        have : 0 < 2^a := by positivity
        omega
  rw [ha'] at ha
  omega

/-- The nullity implication asked in OEIS A353071. -/
theorem a353071 (n : ℕ) (hn : 0 < n) (hν : nullity n = 2) :
    n%6 = 5 := by
  have h := nullity_two_mod_twelve n hn hν
  omega

theorem coprime_iff_gcd_degree_zero (p q : F[X]) (hp : p ≠ 0) :
    IsCoprime p q ↔ (EuclideanDomain.gcd p q).natDegree = 0 := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  refine ⟨natDegree_eq_zero_of_isUnit, fun hd => ?_⟩
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (zero_dvd_iff.mp
    (h ▸ EuclideanDomain.gcd_dvd_left p q))
  have hc := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)
  have hcoeff := coeff_natDegree (p := EuclideanDomain.gcd p q)
  rw [hd] at hcoeff
  exact (eq_C_of_natDegree_eq_zero hd).symm ▸ (hcoeff.symm ▸ hc.map C)

/-- Exact nullity-two test on its only possible residue class. -/
theorem nullity_two_iff_coprime (n : ℕ) (hn : n%12=5) :
    let p := path (K:=F) ((n+1)/2-1)
    nullity n = 2 ↔ IsCoprime p (p.comp (X+1)) := by
  let j := n/4
  let p := path (K:=F) ((n+1)/2-1)
  change nullity n = 2 ↔ IsCoprime p (p.comp (X+1))
  have hj : 2^1*(2*j+1)-1=n := by dsimp [j]; omega
  have hhalf : (n+1)/2-1=2*j := by dsimp [j]; omega
  have hf := nullity_factor 1 j (by rw [hj]; omega)
  have h3 : n%3=2 := by omega
  have he : p = path (2*j) := by simp only [p, hhalf]
  have hd := coprime_iff_gcd_degree_zero p (p.comp (X+1)) (path_monic_degree _).1.ne_zero
  rw [hd]
  change nullity (2^1*(2*j+1)-1) =
    2^1*(EuclideanDomain.gcd (path (K:=F) (2*j)) (shift (path (2*j)))).natDegree +
      (if (2^1*(2*j+1)-1)%3=2 then 2*(2^1-1) else 0) at hf
  rw [hj, ite_eq_left h3] at hf
  simp only [shift, ← he, pow_one, Nat.reduceSub] at hf
  omega

theorem path_two_coprime :
    IsCoprime (path (K:=F) 2) (shift (path 2)) := by
  refine ⟨1,1, ?_⟩
  have ht : (2:F[X])=0 := by exact CharP.cast_eq_zero _ 2
  rw [show path (K:=F) 2 = X*X+1 by rfl]
  simp only [one_mul, shift, add_comp, mul_comp, X_comp, one_comp]
  calc
    _ = 1 + 2*(X^2+X+1) := by ring
    _ = 1 := by rw [ht, zero_mul, add_zero]

theorem nullity_five : nullity 5 = 2 := by
  have h := nullity_factor 1 1 (by decide)
  have hd := (coprime_iff_gcd_degree_zero (path (K:=F) 2) (shift (path 2))
    (path_monic_degree 2).1.ne_zero).mp path_two_coprime
  change nullity 5 = 2 * (EuclideanDomain.gcd (path (K:=F) 2) (shift (path 2))).natDegree + 2 at h
  simpa [hd] using h

theorem nullity_eleven : nullity 11 = 6 := by
  have h := nullity_factor 2 1 (by decide)
  have hd := (coprime_iff_gcd_degree_zero (path (K:=F) 2) (shift (path 2))
    (path_monic_degree 2).1.ne_zero).mp path_two_coprime
  change nullity 11 = 4 * (EuclideanDomain.gcd (path (K:=F) 2) (shift (path 2))).natDegree + 6 at h
  simpa [hd] using h

#print axioms nullity_eq_gcd
#print axioms nullity_mod_power
#print axioms nullity_mod_four
#print axioms nullity_two_mod_twelve
#print axioms a353071
#print axioms nullity_factor
#print axioms nullity_mod_valuation
#print axioms nullity_two_iff_coprime
#print axioms nullity_five
#print axioms nullity_eleven

end LightsOut
