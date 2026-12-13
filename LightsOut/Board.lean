module

public import LightsOut.Path

@[expose] public section


namespace LightsOut

open Polynomial

abbrev Row (n : ℕ) := Fin n → F
abbrev Board (n : ℕ) := Fin n → Row n

theorem self_add {V : Type*} [AddCommGroup V] [Module F V] (v : V) : v+v=0 := by
  rw [← two_smul F v]
  have h : (2:F) = 0 := by decide
  rw [h, zero_smul]

/-- One-based coordinate extraction with a zero boundary. -/
def extract {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F V]
    (k : ℕ) : (Fin n → V) →ₗ[F] V :=
  if h : 0 < k ∧ k ≤ n then LinearMap.proj ⟨k-1, by omega⟩ else 0

@[simp] theorem extract_zero {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F V]
    (v : Fin n → V) : extract 0 v = 0 := by simp [extract]

@[simp] theorem extract_out {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F V]
    (v : Fin n → V) (k : ℕ) (hk : n < k) : extract k v = 0 := by
  simp [extract, show ¬(0 < k ∧ k ≤ n) by omega]

@[simp] theorem extract_inside {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F V]
    (v : Fin n → V) (i : Fin n) : extract (i.val+1) v = v i := by
  simp [extract, show i.val+1 ≤ n by omega]

/-- Horizontal path adjacency, acting on a row of the board. -/
def adjacent (n : ℕ) : Module.End F (Row n) :=
  LinearMap.pi fun i : Fin n => extract i.val + extract (i.val+2)

/-- Toggle a cell and each in-board orthogonal neighbor. -/
def toggle (n : ℕ) : Module.End F (Board n) :=
  LinearMap.pi fun i : Fin n =>
    (1 + adjacent n).comp (LinearMap.proj i) + extract i.val + extract (i.val+2)

theorem toggle_apply {n : ℕ} (b : Board n) (i j : Fin n) :
    toggle n b i j =
    b i j + (extract i.val b j + extract (i.val+2) b j) +
      (extract j.val (b i) + extract (j.val+2) (b i)) := by
  change (b i j + (extract j.val (b i) + extract (j.val+2) (b i))) +
    extract i.val b j + extract (i.val+2) b j = _
  abel

noncomputable def nullity (n : ℕ) : ℕ := Module.finrank F (LinearMap.ker (toggle n))

noncomputable def evolve {n : ℕ} (k : ℕ) : Module.End F (Row n) :=
  aeval (1 + adjacent n) (path (K := F) k)

@[simp] theorem evolve_zero {n : ℕ} : evolve (n := n) 0 = 1 := by simp [evolve]
@[simp] theorem evolve_one {n : ℕ} : evolve (n := n) 1 = 1 + adjacent n := by simp [evolve]
theorem evolve_step {n : ℕ} (k : ℕ) (v : Row n) :
    evolve (k+2) v = (1 + adjacent n) (evolve (k+1) v) + evolve k v := by
  simp [evolve, path_step k, Module.End.mul_apply]

theorem extract_recur {n : ℕ} {b : Board n} (hb : b ∈ LinearMap.ker (toggle n))
    (k : ℕ) (hk : k < n) :
    extract (k+2) b = (1 + adjacent n) (extract (k+1) b) + extract k b := by
  have h := congrFun (LinearMap.mem_ker.mp hb) (⟨k,hk⟩ : Fin n)
  change (1 + adjacent n) (b ⟨k,hk⟩) + extract k b + extract (k+2) b = 0 at h
  rw [show extract (k+1) b = b ⟨k,hk⟩ from extract_inside b ⟨k,hk⟩]
  have hh := congrArg (fun x => ((1 + adjacent n) (b ⟨k,hk⟩) + extract k b) + x) h
  rwa [← add_assoc, self_add, zero_add, add_zero] at hh

theorem extract_evolve {n : ℕ} {b : Board n} (hb : b ∈ LinearMap.ker (toggle n)) :
    ∀ k ≤ n, extract (k+1) b = evolve k (extract 1 b) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    intro hk
    rw [extract_recur hb 0 (by omega), extract_zero, add_zero, evolve_one]
  | more k h₀ h₁ =>
    intro hk
    rw [show k+2+1=(k+1)+2 by omega, extract_recur hb (k+1) (by omega),
      h₀ (by omega), h₁ (by omega), evolve_step]

noncomputable def chase {n : ℕ} : Row n →ₗ[F] Board n :=
  LinearMap.pi fun i => evolve i.val

theorem chase_ker {n : ℕ} (v : Row n) (hv : v ∈ LinearMap.ker (evolve n)) :
    chase v ∈ LinearMap.ker (toggle n) := by
  rw [LinearMap.mem_ker] at hv ⊢
  have h (k : ℕ) (hk : k ≤ n) : extract (k+1) (chase v) = evolve k v := by
    by_cases hh : k < n
    · exact extract_inside (chase v) ⟨k,hh⟩
    · have he : k = n := by omega
      subst k
      rw [extract_out _ _ (by omega), hv]
  ext i j
  have he : (1 + adjacent n) (evolve i.val v) + extract i.val (chase v) +
        evolve (i.val+1) v = 0 := by
    have hh := i.isLt
    cases hi : i.val with
    | zero =>
      rw [extract_zero, add_zero, evolve_zero, evolve_one]
      exact self_add _
    | succ k =>
      rw [h k (by omega), evolve_step k]
      exact self_add _
  change ((1+adjacent n) (evolve i.val v) + extract i.val (chase v) +
      extract (i.val+2) (chase v)) j = 0
  rw [h (i.val+1) (by omega), he]
  rfl

/-- First row identifies the toggle kernel with the terminal row constraint. -/
noncomputable def rowKernelEquiv (n : ℕ) (hn : 0 < n) :
    LinearMap.ker (toggle n) ≃ₗ[F] LinearMap.ker (evolve (n := n) n) :=
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ ((extract 1).comp (LinearMap.ker (toggle n)).subtype) fun b => by
      change evolve n (extract 1 b.val) = 0
      rw [← extract_evolve b.property n le_rfl, extract_out _ _ (by omega)])
    (LinearMap.codRestrict _ (chase.comp (LinearMap.ker (evolve n)).subtype) fun v =>
      chase_ker v.val v.property)
    (by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change extract 1 (chase v.val) = _
      rw [show extract 1 (chase v.val) = chase v.val ⟨0,hn⟩ from
        extract_inside (chase v.val) ⟨0,hn⟩]
      change evolve 0 v.val = v.val
      simp)
    (by
      apply LinearMap.ext
      intro b
      apply Subtype.ext
      funext i
      change evolve i.val (extract 1 b.val) = b.val i
      have h := extract_evolve b.property i.val i.isLt.le
      rw [extract_inside] at h
      rw [← h])

end LightsOut
