import PathGeometry

open Equiv Function

theorem path_face_count {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s) :
    pathCoFaces n s = Nat.card (Quotient (Perm.SameCycle.setoid (faceStep s h))) := by
  unfold pathCoFaces
  rw [path_no_isolated hn,add_zero,Nat.card_congr (faceClassEquiv h)]

theorem path_face_count_bound {n : ℕ} (hn : 5 ≤ n) {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s)
    (hmove : ∀ u v, pathCoEdge u v → s u v ≠ v) :
    3 * pathCoFaces n s ≤ Nat.card (pathCoArc n) := by
  let f := faceStep s h
  let Q := Quotient (Perm.SameCycle.setoid f)
  have htail (d : pathCoArc n) : (f d).val.1 = d.val.2 := rfl
  have h1 (d : pathCoArc n) : f d ≠ d := by
    intro he
    have same := (congrArg (fun z : pathCoArc n => z.val.1) he).symm.trans (htail d)
    exact pathEdge_irrefl _ (same ▸ d.property)
  have h2 (d : pathCoArc n) : f (f d) ≠ d := by
    intro he
    have hsecond := (htail (f d)).symm.trans (congrArg (fun z : pathCoArc n => z.val.1) he)
    exact hmove d.val.2 d.val.1 d.property.symm hsecond
  classical
  let slot : Q × Fin 3 → pathCoArc n := fun p => (f ^ p.2.val) p.1.out
  have rep (p : Q × Fin 3) : (Quotient.mk _ (slot p) : Q) = p.1 := by
    refine (Quotient.sound ?_).trans p.1.out_eq
    change f.SameCycle ((f^p.2.val) p.1.out) p.1.out
    rw [Perm.sameCycle_pow_left]
  have hslot : Function.Injective slot := by
    rintro ⟨q,i⟩ ⟨q',j⟩ he
    have hq : q=q' := (rep (q,i)).symm.trans ((congrArg (fun z => (Quotient.mk _ z : Q)) he).trans (rep (q',j)))
    subst q'
    suffices i=j by subst j; rfl
    change (f^i.val) q.out=(f^j.val) q.out at he
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (h1 _ he).elim | exact (h1 _ he.symm).elim |
        exact (h2 _ he).elim | exact (h2 _ he.symm).elim
  have hc := Nat.card_le_card_of_injective slot hslot
  rw [Nat.card_prod,Nat.card_fin,mul_comm] at hc
  rwa [path_face_count hn h]
