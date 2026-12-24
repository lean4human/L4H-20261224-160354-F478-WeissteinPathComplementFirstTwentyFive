import Target
import Mathlib.Tactic

open Equiv Function

theorem pathCoEdge.symm {n : ℕ} {a b : Fin n} (h : pathCoEdge a b) :
    pathCoEdge b a := h.elim Or.inr Or.inl

theorem edge_preserve {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s) (v u : Fin n) :
    pathCoEdge v (s v u) ↔ pathCoEdge v u := by
  constructor
  · intro hs
    by_contra hu
    exact hu ((h.1 _ _ hu) ▸ hs)
  · intro hu
    by_contra hs
    have he : s v u = u := (s v).injective (h.1 _ _ hs)
    exact hs (by rwa [he])

def faceStep {n : ℕ} (s : Fin n → Equiv.Perm (Fin n))
    (h : pathCoRotation n s) : Equiv.Perm (pathCoArc n) where
  toFun d := ⟨(d.val.2,s d.val.2 d.val.1), (edge_preserve h _ _).2 d.property.symm⟩
  invFun d := ⟨((s d.val.1).symm d.val.2,d.val.1), ((edge_preserve h _ _).1 (by simpa using d.property)).symm⟩
  left_inv d := by apply Subtype.ext; simp
  right_inv d := by apply Subtype.ext; simp

theorem sameFace_iff {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s) (d e : pathCoArc n) :
    Quot.mk (fun x y : pathCoArc n => y.val = (x.val.2,s x.val.2 x.val.1)) d =
      Quot.mk _ e ↔ (faceStep s h).SameCycle d e := by
  let R := fun x y : pathCoArc n => y.val = (x.val.2,s x.val.2 x.val.1)
  let f := faceStep s h
  constructor
  · intro he
    change Quot.mk R d = Quot.mk R e at he
    have heq := Quot.eqvGen_exact he
    clear he
    induction heq with
    | rel x y hr =>
      have hh : f x = y := Subtype.ext hr.symm
      rw [← hh]
      exact (Perm.SameCycle.refl _ _).apply_right
    | refl x => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro he
    let : Finite (pathCoArc n) := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨k,hk⟩ := he.exists_nat_pow_eq
    change (f^k) d = e at hk
    subst e
    clear he
    change Quot.mk R d = Quot.mk R ((f^k) d)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (Quot.sound rfl)

noncomputable def faceClassEquiv {n : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s) :
    Quot (fun d e : pathCoArc n => e.val = (d.val.2,s d.val.2 d.val.1)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (faceStep s h)) :=
  Equiv.ofBijective
    (Quot.lift (fun d => Quotient.mk _ d)
      (fun d e he => Quotient.sound ((sameFace_iff h d e).1 (Quot.sound he))))
    ⟨fun q r => Quot.inductionOn q (fun d => Quot.inductionOn r (fun e he =>
      (sameFace_iff h d e).2 (Quotient.exact he))), fun q => ⟨Quot.mk _ q.out,q.out_eq⟩⟩

theorem pathEdge_irrefl {n : ℕ} (v : Fin n) : ¬ pathCoEdge v v := by
  unfold pathCoEdge
  omega

theorem path_connected {n : ℕ} (hn : 5 ≤ n) : Nat.card (Quot (@pathCoEdge n)) = 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨3, by omega⟩
  have all (v : Fin n) : Quot.mk (@pathCoEdge n) v = Quot.mk _ a := by
    have hv := v.isLt
    by_cases h0 : v.val = 0
    · rw [show v = a from Fin.ext h0]
    by_cases h1 : v.val = 1
    · exact (Quot.sound (show pathCoEdge v b from Or.inl (by change v.val + 1 < 3; omega))).trans
        (Quot.sound (show pathCoEdge b a from Or.inr (by change 0 + 1 < 3; decide)))
    · exact Quot.sound (Or.inr (by change 0 + 1 < v.val; omega))
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quot.mk _ a⟩⟩
  intro x y
  induction x using Quot.inductionOn with | h x =>
  induction y using Quot.inductionOn with | h y =>
  exact (all x).trans (all y).symm

theorem path_two_neighbors {n : ℕ} (hn : 5 ≤ n) (v : Fin n) :
    ∃ a b, a ≠ b ∧ pathCoEdge v a ∧ pathCoEdge v b := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  let e : Fin n := ⟨4, by omega⟩
  have hv := v.isLt
  by_cases h0 : v.val = 0
  · exact ⟨c, d, (by simp [Fin.ext_iff, c, d]), Or.inl (by change v.val + 1 < 2; omega),
      Or.inl (by change v.val + 1 < 3; omega)⟩
  by_cases h1 : v.val = 1
  · exact ⟨d, e, (by simp [Fin.ext_iff, d, e]), Or.inl (by change v.val + 1 < 3; omega),
      Or.inl (by change v.val + 1 < 4; omega)⟩
  by_cases h2 : v.val = 2
  · exact ⟨a, e, (by simp [Fin.ext_iff, a, e]), Or.inr (by change 0 + 1 < v.val; omega),
      Or.inl (by change v.val + 1 < 4; omega)⟩
  · exact ⟨a, b, (by simp [Fin.ext_iff, a, b]), Or.inr (by change 0 + 1 < v.val; omega),
      Or.inr (by change 1 + 1 < v.val; omega)⟩

theorem path_no_isolated {n : ℕ} (hn : 5 ≤ n) :
    Nat.card {v : Fin n // ∀ u, ¬ pathCoEdge v u} = 0 := by
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun v => by
    obtain ⟨a, _, _, ha, _⟩ := path_two_neighbors hn v.val
    exact v.property a ha⟩)

theorem path_rotation_moves {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Perm (Fin n)}
    (h : pathCoRotation n s) (v u : Fin n) (hu : pathCoEdge v u) : s v u ≠ u := by
  intro hfix
  obtain ⟨a, b, hab, ha, hb⟩ := path_two_neighbors hn v
  have one (w : Fin n) (hw : pathCoEdge v w) : u = w := by
    obtain ⟨k,hk⟩ := (h.2 v u w hu hw).exists_nat_pow_eq
    exact (Perm.pow_apply_eq_self_of_apply_eq_self hfix k).symm.trans hk
  exact hab ((one a ha).symm.trans (one b hb))
