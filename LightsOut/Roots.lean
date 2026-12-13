module

public import LightsOut.Path

@[expose] public section

namespace LightsOut
open Polynomial
open scoped BigOperators Classical

section
variable {K : Type*} [Field K] [hchar : CharP K 2]

theorem add_one_twice (x : K) : (x+1)+1 = x := by
  have h : (1:K)+1=0 := by
    rw [← Nat.cast_one (R := K), ← Nat.cast_add]
    exact CharP.cast_eq_zero K 2
  rw [add_assoc, h, add_zero]

noncomputable def shift (p : K[X]) : K[X] := p.comp (X+1)

omit [CharP K 2] in
theorem shift_ne_zero {p : K[X]} (hp : p ≠ 0) : shift p ≠ 0 := by
  simpa [shift] using (Polynomial.comp_X_add_C_eq_zero_iff (p := p) (t := (1 : K))).not.mpr hp

omit [CharP K 2] in
theorem mult_shift (p : K[X]) (x : K) :
    (shift p).rootMultiplicity x = p.rootMultiplicity (x+1) := by
  simpa [shift] using
    (rootMultiplicity_comp_C_mul_X_add_C p (1:K) 1 x isUnit_one)

omit [CharP K 2] in
theorem mult_pow {p : K[X]} (hp : p ≠ 0) (x : K) (n : ℕ) :
    (p^n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

omit [CharP K 2] in
theorem mult_gcd [DecidableEq K] (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (x : K) :
    (EuclideanDomain.gcd p q).rootMultiplicity x =
      min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  have hg := (show EuclideanDomain.gcd p q ≠ 0 from fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left p q)))
  have h (k : ℕ) :
      k ≤ (EuclideanDomain.gcd p q).rootMultiplicity x ↔
      k ≤ min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
    rw [le_min_iff, le_rootMultiplicity_iff hg, le_rootMultiplicity_iff hp,
      le_rootMultiplicity_iff hq]
    exact ⟨fun hd => ⟨dvd_trans hd (EuclideanDomain.gcd_dvd_left p q),
      dvd_trans hd (EuclideanDomain.gcd_dvd_right p q)⟩,
      fun ⟨ha,hb⟩ => EuclideanDomain.dvd_gcd ha hb⟩
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem sum_pair_dvd (s : Finset K) (w : K → ℕ) (d : ℕ)
    (hs : ∀ x ∈ s, x+1 ∈ s) (hw : ∀ x ∈ s, w (x+1) = w x)
    (hd : ∀ x ∈ s, d ∣ w x) :
    2*d ∣ ∑ x ∈ s, w x := by
  classical
  refine Finset.strongInductionOn s ?_ hs hw hd
  intro s ih hs hw hd
  by_cases he : s.Nonempty
  · obtain ⟨x,hx⟩ := he
    have hy := hs x hx
    have hxy : x+1 ≠ x := by simp
    let t := (s.erase x).erase (x+1)
    have ht : t ⊂ s := Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset _ _) (Finset.erase_ssubset hx)
    have ht_mem {z} (hz : z ∈ t) : z ∈ s := ht.subset hz
    have hs' : ∀ z ∈ t, z+1 ∈ t := by
      intro z hz
      obtain ⟨hzy,hhz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx,hzs⟩ := Finset.mem_erase.mp hhz
      simp only [t, Finset.mem_erase]
      refine ⟨fun e => hzx (add_right_cancel e), fun e => hzy ?_, hs z hzs⟩
      rw [← e, add_one_twice]
    have hr := ih t ht hs' (fun z hz => hw z (ht_mem hz)) (fun z hz => hd z (ht_mem hz))
    have h₁ := Finset.sum_erase_add s w hx
    have h₂ := Finset.sum_erase_add (s.erase x) w (Finset.mem_erase.mpr ⟨hxy,hy⟩)
    rw [← h₁, ← h₂, hw x hx, add_assoc, ← two_mul]
    exact dvd_add hr (Nat.mul_dvd_mul_left 2 (hd x hx))
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

include hchar in
theorem gcd_degree_factor_and_mod [IsAlgClosed K] [DecidableEq K] (a j : ℕ) :
    let n := 2^a * (2*j+1) - 1
    let p := path (K := K) n
    let b := path (K:=K) (2*j)
    (EuclideanDomain.gcd p (shift p)).natDegree =
       2^a*(EuclideanDomain.gcd b (shift b)).natDegree + (if n%3=2 then 2*(2^a-1) else 0) ∧
    (EuclideanDomain.gcd p (shift p)).natDegree ≡
      (if n%3=2 then 2*(2^a-1) else 0) [MOD 2^(a+2)] := by
  classical
  let n := 2^a * (2*j+1) - 1
  let p := path (K := K) n
  let g := EuclideanDomain.gcd p (shift p)
  let q : K[X] := path j + if j = 0 then 0 else path (j-1)
  let e := 2^a-1
  let d := 2^(a+1)
  let b := path (K:=K) (2*j)
  let gb := EuclideanDomain.gcd b (shift b)
  change g.natDegree = 2^a*gb.natDegree + (if n%3=2 then 2*e else 0) ∧
    g.natDegree ≡ (if n%3=2 then 2*e else 0) [MOD 2^(a+2)]
  have hp : p ≠ 0 := (path_monic_degree n).1.ne_zero
  have hg : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left p (shift p)))
  have hfac : p = X^e * q^d := path_factor a j
  have hq : q ≠ 0 := by
    intro he
    have hd : d ≠ 0 := by dsimp [d]; positivity
    apply hp
    simp [hfac, he, zero_pow hd]
  have hq0 : q.eval 0 ≠ 0 := by
    have h := path_eval_zero (K := K) (2*j)
    rw [(path_double j).1] at h
    change (q^2).eval 0 = _ at h
    rw [eval_pow] at h
    simp only [show (2*j)%2=0 by omega, ite_true] at h
    exact fun hz => by simp [hz] at h
  have hX (x : K) : (X : K[X]).rootMultiplicity x = if x=0 then 1 else 0 := by
    simpa using (rootMultiplicity_X_sub_C (x := x) (y := (0:K)))
  have hm (x : K) : p.rootMultiplicity x =
      e*(if x=0 then 1 else 0) + d*q.rootMultiplicity x := by
    rw [hfac, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hq)),
      mult_pow X_ne_zero x, mult_pow hq x, hX]
  have hm0 : p.rootMultiplicity 0 = e := by
    simp [hm, rootMultiplicity_eq_zero (show ¬ q.IsRoot 0 from hq0)]
  have hm1 : p.rootMultiplicity 1 = 0 ∨ d ≤ p.rootMultiplicity 1 := by
    rw [hm]
    by_cases h : q.rootMultiplicity 1 = 0
    · left; simp [h]
    · right; simp only [one_ne_zero, ite_false, mul_zero, zero_add]
      exact Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero h)
  have hmin (x : K) : g.rootMultiplicity x = min (p.rootMultiplicity x) (p.rootMultiplicity (x+1)) := by
    rw [mult_gcd p (shift p) hp (shift_ne_zero hp), mult_shift]
  have hinv (x : K) : g.rootMultiplicity (x+1) = g.rootMultiplicity x := by
    rw [hmin, hmin, add_one_twice, min_comm]
  have hspecial : g.rootMultiplicity 0 = if n%3=2 then e else 0 := by
    have he : e < d := by
      dsimp [e,d]
      rw [pow_succ]
      have hh : 0 < 2^a := by positivity
      omega
    have heval := path_eval_one (K := K) n
    rw [hmin, zero_add, hm0]
    split_ifs with h
    · have hr : p.IsRoot 1 := by simpa [p, h] using heval
      have hpos := rootMultiplicity_pos'.2 ⟨hp,hr⟩
      rcases hm1 with hzero | hlarge
      · omega
      · exact min_eq_left (he.le.trans hlarge)
    · have hr : ¬p.IsRoot 1 := by
        change (path (K:=K) n).eval 1 ≠ 0
        rw [heval, ite_eq_right h]
        exact one_ne_zero
      simp [rootMultiplicity_eq_zero hr]
  let s := g.roots.toFinset ∪ {0,1}
  let w (x : K) := if x = 0 ∨ x = 1 then 0 else g.rootMultiplicity x
  have hmem (x : K) : x ∈ g.roots.toFinset ↔ 0 < g.rootMultiplicity x := by
    rw [Multiset.mem_toFinset, mem_roots hg, rootMultiplicity_pos']
    exact ⟨fun h => ⟨hg,h⟩, And.right⟩
  have hexc (x : K) : (x+1=0 ∨ x+1=1) ↔ (x=0 ∨ x=1) := by
    have hz : x+1=0 ↔ x=1 := by
      constructor
      · intro h; calc x = (x+1)+1 := (add_one_twice x).symm
                     _ = 1 := by rw [h, zero_add]
      · rintro rfl; simpa using add_one_twice (0:K)
    simp [hz, or_comm]
  have hs (x) (hx : x ∈ s) : x+1 ∈ s := by
    simp only [s, Finset.mem_union, hmem, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rwa [hinv, hexc]
  have hw (x : K) : w (x+1) = w x := by simp only [w, hinv, hexc]
  have hdvd (x : K) : d ∣ w x := by
    by_cases hx : x=0 ∨ x=1
    · simp [w, hx]
    · have hx' := mt (hexc x).mp hx
      simp only [not_or] at hx hx'
      dsimp only [w]
      rw [ite_eq_right (not_or.mpr hx), hmin, hm x, hm (x+1), ite_eq_right hx.1, ite_eq_right hx'.1]
      simp only [mul_zero, zero_add]
      rcases le_total (d*q.rootMultiplicity x) (d*q.rootMultiplicity (x+1)) with h | h
      · rw [min_eq_left h]; exact dvd_mul_right _ _
      · rw [min_eq_right h]; exact dvd_mul_right _ _
  have hsum := sum_pair_dvd s w d hs (fun x _ => hw x) (fun x _ => hdvd x)
  have hsplit : g.natDegree = (∑ x ∈ s, w x) + 2*g.rootMultiplicity 0 := by
    have hcard : (∑ x ∈ s, g.rootMultiplicity x) = g.natDegree := by
      simp_rw [← count_roots]
      rw [Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx)),
        IsAlgClosed.card_roots_eq_natDegree]
    have hh : g.rootMultiplicity 1 = g.rootMultiplicity 0 := by simpa using hinv (0:K)
    have hw' (x : K) : g.rootMultiplicity x =
        w x + (if x=0 then g.rootMultiplicity 0 else 0) +
          (if x=1 then g.rootMultiplicity 0 else 0) := by
      by_cases h₀ : x=0
      · subst x; simp [w]
      · by_cases h₁ : x=1
        · subst x; simp [w, hh]
        · simp [w, h₀,h₁]
    rw [← hcard]
    rw [Finset.sum_congr rfl (fun x _ => hw' x), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [s, two_mul, add_assoc]
  constructor
  · have hb : b ≠ 0 := (path_monic_degree (2*j)).1.ne_zero
    have hgb : gb ≠ 0 := fun h => hb (zero_dvd_iff.mp
      (h ▸ EuclideanDomain.gcd_dvd_left b (shift b)))
    have hbmult (x : K) : b.rootMultiplicity x = 2*q.rootMultiplicity x := by
      rw [show b=q^2 from (path_double j).1, mult_pow hq]
    have hbmin (x : K) :
        gb.rootMultiplicity x = 2*min (q.rootMultiplicity x) (q.rootMultiplicity (x+1)) := by
      rw [mult_gcd b (shift b) hb (shift_ne_zero hb), mult_shift,
        hbmult, hbmult, mul_min]
    have hz : q.rootMultiplicity 0 = 0 :=
      rootMultiplicity_eq_zero (show ¬q.IsRoot 0 from hq0)
    have hwgb (x : K) : w x = 2^a * gb.rootMultiplicity x := by
      by_cases hx : x=0 ∨ x=1
      · rcases hx with rfl | rfl
        · simp [w, hbmin, hz]
        · have h11 : (1:K)+1=0 := by simpa using add_one_twice (0:K)
          simp [w, hbmin, h11, hz]
      · have hx' := mt (hexc x).mp hx
        simp only [not_or] at hx hx'
        dsimp only [w]
        rw [ite_eq_right (not_or.mpr hx), hmin, hm x, hm (x+1),
          ite_eq_right hx.1, ite_eq_right hx'.1]
        simp only [mul_zero, zero_add]
        rw [← mul_min, hbmin, ← mul_assoc, ← pow_succ]
    have hbs (x : K) (hx : x ∈ gb.roots) : x ∈ s := by
      have hpos : 0 < gb.rootMultiplicity x := by
        rw [← count_roots]
        exact Multiset.count_pos.mpr hx
      have hpos' : 0 < w x := by rw [hwgb]; positivity
      by_cases he : x=0 ∨ x=1
      · exact Finset.mem_union_right _ (by simpa only [Finset.mem_insert, Finset.mem_singleton] using he)
      · rw [show w x = g.rootMultiplicity x by simp [w, he]] at hpos'
        exact Finset.mem_union_left _ ((hmem x).mpr hpos')
    have hcard : (∑ x ∈ s, gb.rootMultiplicity x) = gb.natDegree := by
      simp_rw [← count_roots]
      rw [Multiset.sum_count_eq_card hbs, IsAlgClosed.card_roots_eq_natDegree]
    rw [hsplit, Finset.sum_congr rfl (fun x _ => hwgb x), ← Finset.mul_sum, hcard, hspecial]
    split <;> simp_all
  · obtain ⟨k,hk⟩ := hsum
    rw [hsplit, hk, hspecial, show 2*d = 2^(a+2) by dsimp [d]; rw [pow_succ (2:ℕ) (a+1), Nat.mul_comm]]
    split <;> simp [Nat.ModEq, Nat.add_mod]

end
end LightsOut
