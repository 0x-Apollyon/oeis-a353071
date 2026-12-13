module

public import LightsOut.Board
public import Mathlib.Algebra.Field.ZMod
-- Restores the visibility this file had before conversion to a module.
public import Batteries.Classes.Cast
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Topology.WithTopology

@[expose] public section


namespace LightsOut
open Polynomial Module

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def P (n : ℕ) : F[X] := path n
abbrev Quot (n : ℕ) := AdjoinRoot (P n)
noncomputable def root (n : ℕ) : Quot n := AdjoinRoot.root (P n)
noncomputable def mk (n : ℕ) : F[X] →ₐ[F] Quot n := AdjoinRoot.mkₐ (P n)

noncomputable def embed (n : ℕ) : Row n →ₗ[F] Quot n :=
  (Pi.basisFun F (Fin n)).constr F fun i => mk n (path i.val)

def spike (n k : ℕ) (c : F) : Row n :=
  fun j => if j.val+1 = k then c else 0

theorem spike_single {n : ℕ} (i : Fin n) (c : F) :
    spike n (i.val+1) c = Pi.single i c := by
  classical
  ext j
  simp [spike, Pi.single_apply, Fin.ext_iff, eq_comm]

theorem extract_spike (n k l : ℕ) (c : F) :
    extract k (spike n l c) = if (0 < k ∧ k ≤ n) ∧ k=l then c else 0 := by
  by_cases h : 0 < k ∧ k ≤ n
  · have hk : k-1+1 = k := by omega
    simp [extract, h, spike, hk]
  · simp [extract, h]

theorem adjacent_spike {n k : ℕ} (h : 0 < k ∧ k ≤ n) (c : F) :
    adjacent n (spike n k c) = spike n (k-1) c + spike n (k+1) c := by
  ext j
  change extract j.val (spike n k c) + extract (j.val+2) (spike n k c) =
    (spike n (k-1) c) j + (spike n (k+1) c) j
  rw [extract_spike, extract_spike]
  simp only [spike]
  have h₀ : ((0 < j.val ∧ j.val ≤ n) ∧ j.val=k) ↔ j.val+1=k+1 := by omega
  have h₁ : ((0 < j.val+2 ∧ j.val+2 ≤ n) ∧ j.val+2=k) ↔ j.val+1=k-1 := by omega
  simp only [h₀,h₁]
  exact add_comm _ _

theorem embed_single {n : ℕ} (i : Fin n) (c : F) :
    embed n (Pi.single i c) = c • mk n (path i.val) := by
  rw [show Pi.single i c = c • Pi.basisFun F (Fin n) i by
    ext j; simp [Pi.basisFun_apply, Pi.single_apply]]
  rw [map_smul, embed, Basis.constr_basis]

theorem embed_spike {n k : ℕ} (hk : 0 < k ∧ k ≤ n+1) (c : F) :
    embed n (spike n k c) = c • mk n (path (k-1)) := by
  by_cases h : k ≤ n
  · let i : Fin n := ⟨k-1, by omega⟩
    have hi : i.val+1 = k := by dsimp [i]; omega
    rw [← hi, spike_single, embed_single, Nat.add_sub_cancel]
  · have hk' : k = n+1 := by omega
    subst k
    have hs : spike n (n+1) c = 0 := by ext j; simp [spike, show j.val ≠ n by omega]
    rw [hs, map_zero, Nat.add_sub_cancel]
    have hp : mk n (path n) = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl (P n))
    rw [hp, smul_zero]

theorem step_root {n : ℕ} (x : F[X]) :
    mk n (X*x) = root n * mk n x := by
  rw [map_mul]
  rfl

theorem embed_intertwine (n : ℕ) (v : Row n) :
    embed n (adjacent n v) = root n * embed n v := by
  have he : (embed n).comp (adjacent n) =
      (LinearMap.mulLeft F (root n)).comp (embed n) := by
    apply LinearMap.pi_ext
    intro i c
    change embed n (adjacent n (Pi.single i c)) = root n * embed n (Pi.single i c)
    rw [← spike_single, adjacent_spike (by omega), map_add,
      embed_spike (k:=i.val+2) (by omega), embed_spike (k:=i.val+1) (by omega)]
    cases hi : i.val with
    | zero =>
      simp only [Nat.reduceAdd, Nat.reduceSub, path_zero, path_one, map_one]
      have hz : spike n 0 c = 0 := by ext j; simp [spike]
      rw [hz, map_zero, zero_add, mul_smul_comm, mul_one]
      rfl
    | succ j =>
      rw [show j+1+1-1=j+1 by omega,
        show j+1+1+1-1=j+2 by omega,
        embed_spike (by omega), Nat.add_sub_cancel, path_step,
        map_add, step_root, smul_add, mul_smul_comm]
      let z := c • mk n (path j)
      let t := c • (root n * mk n (path (j+1)))
      change z + (t+z) = t
      rw [add_comm t z, ← add_assoc, ← two_smul F z, show (2:F)=0 by decide,
        zero_smul, zero_add]
  exact LinearMap.congr_fun he v

theorem embed_evolve (n k : ℕ) (v : Row n) :
    embed n (evolve k v) = (aeval (1+root n) (path (K:=F) k)) * embed n v := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [evolve_one, path_one, aeval_X, add_mul]
    change embed n (v + adjacent n v) = _
    rw [map_add, embed_intertwine, one_mul]
  | more k h₀ h₁ =>
    rw [evolve_step, path_step k]
    simp only [map_add, map_mul, aeval_X]
    change embed n (evolve (k+1) v + adjacent n (evolve (k+1) v)) + _ = _
    rw [map_add, embed_intertwine, h₀, h₁]
    ring

theorem embed_surj (n : ℕ) : Function.Surjective (embed n) := by
  classical
  let S : Polynomial.Sequence F :=
    ⟨path, fun i => (degree_eq_natDegree (path_monic_degree i).1.ne_zero).trans
      (congrArg (fun k : ℕ => (k : WithBot ℕ)) (path_monic_degree i).2)⟩
  intro q
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective q
  let rem := f %ₘ P n
  have he : mk n rem = AdjoinRoot.mk (P n) f := by
    have hh := congrArg (mk n) (modByMonic_add_div f (P n))
    have hp : mk n (P n) = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rwa [map_add, map_mul, hp, zero_mul, add_zero] at hh
  rw [← he]
  show mk n rem ∈ LinearMap.range (embed n)
  have hs : rem ∈ Submodule.span F (S '' Set.Iio n) := by
    have hunit (i : ℕ) (_ : i < n) : IsUnit (S i).leadingCoeff := by
      change IsUnit (path (K:=F) i).leadingCoeff
      rw [(path_monic_degree i).1.leadingCoeff]
      exact isUnit_one
    rw [S.span_degreeLT hunit, mem_degreeLT]
    have hr := degree_modByMonic_lt f (path_monic_degree (K:=F) n).1
    rwa [degree_eq_natDegree (path_monic_degree n).1.ne_zero,
      (path_monic_degree (K:=F) n).2] at hr
  have hspan (x : F[X]) (hx : x ∈ Submodule.span F (S '' Set.Iio n)) :
      mk n x ∈ LinearMap.range (embed n) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      have hn : i < n := hi
      exact ⟨Pi.single ⟨i,hn⟩ 1, by rw [embed_single, one_smul]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using (LinearMap.range (embed n)).add_mem hx hy
    | smul t x _ hx => simpa using (LinearMap.range (embed n)).smul_mem t hx
  exact hspan rem hs

noncomputable def embedEquiv (n : ℕ) : Row n ≃ₗ[F] Quot n := by
  letI : FiniteDimensional F (Quot n) := (AdjoinRoot.powerBasis (path_monic_degree n).1.ne_zero).finite
  exact LinearEquiv.ofBijective (embed n) ⟨
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by
        change Module.finrank F (Row n) = Module.finrank F (F[X] ⧸ Ideal.span {P n})
        rw [finrank_quotient_span_eq_natDegree]
        simpa [P] using (path_monic_degree (K:=F) n).2.symm)).mpr (embed_surj n),
    embed_surj n⟩

theorem quotient_mult_nullity (p q : F[X]) (hp : p ≠ 0) :
    Module.finrank F (LinearMap.ker (LinearMap.mulLeft F (AdjoinRoot.mk p q))) =
      (EuclideanDomain.gcd p q).natDegree := by
  classical
  let g := EuclideanDomain.gcd p q
  let m := LinearMap.mulLeft F (AdjoinRoot.mk p q)
  let t := (AdjoinRoot.algHomOfDvd F p g (EuclideanDomain.gcd_dvd_left _ _)).toLinearMap
  have hg : g ≠ 0 := by
    intro h; exact hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left p q))
  have : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  have ht (f : F[X]) : t (AdjoinRoot.mk p f) = AdjoinRoot.mk g f := by
    change AdjoinRoot.algHomOfDvd F p g (EuclideanDomain.gcd_dvd_left p q) (AdjoinRoot.mk p f) = _
    rw [AdjoinRoot.coe_algHomOfDvd]
    change aeval (AdjoinRoot.root g) f = AdjoinRoot.mk g f
    exact AdjoinRoot.aeval_eq f
  have hsurj : Function.Surjective t := by
    intro x; obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨AdjoinRoot.mk p f, ht f⟩
  have hrt : m.range = t.ker := by
    ext x
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [LinearMap.mem_ker, ht, AdjoinRoot.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := hx
      obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
      change g ∣ f
      have hf : AdjoinRoot.mk p f = AdjoinRoot.mk p (q*a) := by simpa [m, map_mul] using hz.symm
      have ht' := congrArg t hf
      rw [ht,ht, map_mul, AdjoinRoot.mk_eq_zero.mpr (EuclideanDomain.gcd_dvd_right p q),
        zero_mul] at ht'
      exact AdjoinRoot.mk_eq_zero.mp ht'
    · rintro ⟨w,rfl⟩
      refine ⟨AdjoinRoot.mk p (EuclideanDomain.gcdB p q * w), ?_⟩
      change AdjoinRoot.mk p q * AdjoinRoot.mk p (EuclideanDomain.gcdB p q * w) =
        AdjoinRoot.mk p (g*w)
      rw [show g = _ from EuclideanDomain.gcd_eq_gcd_ab p q, add_mul, map_add, map_mul (AdjoinRoot.mk p) (p * _),
        map_mul (AdjoinRoot.mk p) p, AdjoinRoot.mk_eq_zero.mpr (dvd_refl p), zero_mul, zero_mul,
        zero_add, mul_assoc]
      simp only [map_mul]
  have h₁ := m.finrank_range_add_finrank_ker
  have h₂ := t.finrank_range_add_finrank_ker
  rw [hrt] at h₁
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h₂
  change Module.finrank F (F[X] ⧸ Ideal.span {g}) + _ = _ at h₂
  rw [finrank_quotient_span_eq_natDegree] at h₂
  change Module.finrank F m.ker = g.natDegree
  omega

theorem nullity_eq_gcd (n : ℕ) (hn : 0 < n) :
    nullity n = (EuclideanDomain.gcd (path (K:=F) n) ((path (K:=F) n).comp (X+1))).natDegree := by
  classical
  let q : F[X] := (path n).comp (X+1)
  let m := LinearMap.mulLeft F (AdjoinRoot.mk (P n) q)
  have hint (v : Row n) : embedEquiv n (evolve n v) = m (embedEquiv n v) := by
    change embed n (evolve n v) = AdjoinRoot.mk (P n) q * embed n v
    rw [embed_evolve]
    congr 1
    dsimp only [q]
    rw [← AdjoinRoot.aeval_eq, aeval_comp, map_add, aeval_X, map_one, add_comm (AdjoinRoot.root _) 1]
    rfl
  have he : LinearMap.ker (evolve (n := n) n) ≃ₗ[F] m.ker :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _ ((embedEquiv n).toLinearMap.comp (LinearMap.ker (evolve n)).subtype)
        fun v => by
          change m (embedEquiv n v.val) = 0
          rw [← hint, LinearMap.mem_ker.mp v.property, map_zero])
      (LinearMap.codRestrict _ ((embedEquiv n).symm.toLinearMap.comp m.ker.subtype)
        fun v => by
          change evolve n ((embedEquiv n).symm v.val) = 0
          apply (embedEquiv n).injective
          rw [hint, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp v.property, map_zero])
      (by apply LinearMap.ext; intro v; apply Subtype.ext; exact (embedEquiv n).apply_symm_apply v.val)
      (by apply LinearMap.ext; intro v; apply Subtype.ext; exact (embedEquiv n).symm_apply_apply v.val)
  exact ((rowKernelEquiv n hn).finrank_eq.trans he.finrank_eq).trans
    (quotient_mult_nullity (P n) q (path_monic_degree n).1.ne_zero)

end LightsOut
