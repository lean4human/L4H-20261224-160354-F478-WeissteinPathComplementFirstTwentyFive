import PathWitness

open Equiv Function

def lookupCell {n : ℕ} (data : Array ℕ) (i j : Fin n) : ℕ :=
  ((data.getD i.val 0) >>> (12 * j.val)) % 4096

def packedTable {n : ℕ} (data : Array ℕ) (i j : Fin n) : Fin n :=
  ⟨lookupCell data i j % n, Nat.mod_lt _ ((by have := i.isLt; omega))⟩

theorem table_inj_via_inverse {n : ℕ} (t inv : Fin n → Fin n → Fin n)
    (h : ∀ v u, inv v (t v u) = u) : ∀ v, Function.Injective (t v) := by
  intro v
  exact LeftInverse.injective (h v)

theorem table_rotation_from_root {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ v, Function.Injective (t v))
    (hf : ∀ v u, ¬ pathCoEdge v u → t v u=u)
    (root : Fin n → Fin n) (steps : Fin n → Fin n → ℕ)
    (hc : ∀ v u, pathCoEdge v u → (t v)^[steps v u] (root v)=u) :
    pathCoRotation n (tableRotation t h) := by
  refine ⟨hf,?_⟩
  intro v u w hu hw
  have reach (x : Fin n) (hx : pathCoEdge v x) :
      (tableRotation t h v).SameCycle (root v) x := by
    have he : ((tableRotation t h v)^steps v x) (root v)=x := by
      rw [Perm.coe_pow]
      exact hc _ _ hx
    have hh := (Perm.SameCycle.refl (tableRotation t h v) (root v)).pow_right (n:=steps v x)
    rwa [he] at hh
  exact (reach u hu).symm.trans (reach w hw)
