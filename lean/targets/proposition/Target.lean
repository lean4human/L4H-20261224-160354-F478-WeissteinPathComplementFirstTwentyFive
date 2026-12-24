import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Floor

def pathCoEdge {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 < j.val ∨ j.val + 1 < i.val

abbrev pathCoArc (n : ℕ) := {d : Fin n × Fin n // pathCoEdge d.1 d.2}

def pathCoRotation (n : ℕ) (s : Fin n → Equiv.Perm (Fin n)) : Prop :=
  (∀ v u, ¬ pathCoEdge v u → s v u = u) ∧
  ∀ v u w, pathCoEdge v u → pathCoEdge v w → (s v).SameCycle u w

noncomputable def pathCoFaces (n : ℕ) (s : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun d e : pathCoArc n => e.val = (d.val.2, s d.val.2 d.val.1))) +
    Nat.card {v : Fin n // ∀ u : Fin n, ¬ pathCoEdge v u}

def pathCoRealizes (n g : ℕ) : Prop :=
  ∃ s : Fin n → Equiv.Perm (Fin n), pathCoRotation n s ∧
    2 * (n : ℤ) - (Nat.card (pathCoArc n) : ℤ) + 2 * (pathCoFaces n s : ℤ) =
      4 * (Nat.card (Quot (@pathCoEdge n)) : ℤ) - 4 * (g : ℤ)

def pathCoMinimum (n g : ℕ) : Prop :=
  pathCoRealizes n g ∧ ∀ h : ℕ, pathCoRealizes n h → g ≤ h

def pathCoEuler (n : ℕ) : ℤ := ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

def wishpool_target_prop : Prop :=
  ∃ gs : Fin 25 → ℕ,
    List.ofFn gs = [0,0,0,0,0,0,1,1,2,3,3,5,6,7,9,11,13,15,17,20,23,25,28,32,35] ∧
    ∀ k : Fin 25, let n := k.val + 1
                  pathCoMinimum n (gs k) ∧
                  ((gs k : ℤ) ≠ pathCoEuler n ↔ n ∈ [1, 7, 10])
