import PathBound

open Equiv Function

theorem path_triangular_of_card {n : ℕ} (hn : 5 ≤ n)
    {s : Fin n → Perm (Fin n)} (h : pathCoRotation n s)
    (hc : 3 * pathCoFaces n s = Nat.card (pathCoArc n)) :
    ∀ u v, pathCoEdge u v → s (s v u) v = u ∧ s u (s v u) = v := by
  let f := faceStep s h
  let Q := Quotient (Perm.SameCycle.setoid f)
  have first (d : pathCoArc n) : (f d).val.1 = d.val.2 := rfl
  have once (d : pathCoArc n) : f d ≠ d := by
    intro eq
    have same := (congrArg (fun z : pathCoArc n => z.val.1) eq).symm.trans (first d)
    exact pathEdge_irrefl _ (same ▸ d.property)
  have twice (d : pathCoArc n) : f (f d) ≠ d := by
    intro eq
    exact path_rotation_moves hn h d.val.2 d.val.1 d.property.symm
      ((first (f d)).symm.trans (congrArg (fun z : pathCoArc n => z.val.1) eq))
  classical
  let slot : Q × Fin 3 → pathCoArc n := fun p => (f ^ p.2.val) p.1.out
  have rep (q : Q) (i : ℕ) : (Quotient.mk _ ((f ^ i) q.out) : Q) = q := by
    refine (Quotient.sound ?_).trans q.out_eq
    change f.SameCycle ((f ^ i) q.out) q.out
    rw [Perm.sameCycle_pow_left]
  have injective : Function.Injective slot := by
    rintro ⟨q,i⟩ ⟨q',j⟩ eq
    have same : q = q' := (rep q i.val).symm.trans
      ((congrArg (fun z => (Quotient.mk _ z : Q)) eq).trans (rep q' j.val))
    subst q'
    suffices i = j by subst j; rfl
    change (f ^ i.val) q.out = (f ^ j.val) q.out at eq
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (once _ eq).elim | exact (once _ eq.symm).elim |
        exact (twice _ eq).elim | exact (twice _ eq.symm).elim
  have surjective : Function.Surjective slot := by
    apply (Nat.bijective_iff_injective_and_card slot).mpr ⟨injective, ?_⟩ |>.2
    rw [Nat.card_prod, Nat.card_fin, mul_comm, ← path_face_count hn h]
    exact hc
  have cube (q : Q) : (f ^ 3) q.out = q.out := by
    obtain ⟨⟨q',i⟩, eq⟩ := surjective ((f ^ 3) q.out)
    have same : q' = q := (rep q' i.val).symm.trans
      ((congrArg (fun z => (Quotient.mk _ z : Q)) eq).trans (rep q 3))
    subst q'
    fin_cases i
    · exact eq.symm
    · exact (twice _ (f.injective eq).symm).elim
    · exact (once _ (f.injective (f.injective eq)).symm).elim
  intro u v huv
  let d : pathCoArc n := ⟨(u,v),huv⟩
  obtain ⟨⟨q,i⟩, eq⟩ := surjective d
  have fixed : (f ^ 3) d = d := by
    rw [← eq]
    change (f ^ 3) ((f ^ i.val) q.out) = (f ^ i.val) q.out
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, cube]
  have pair := congrArg Subtype.val fixed
  change (s (s v u) v, s (s (s v u) v) (s v u)) = (u,v) at pair
  obtain ⟨a,b⟩ := Prod.mk.inj pair
  rw [a] at b
  exact ⟨a, b⟩
