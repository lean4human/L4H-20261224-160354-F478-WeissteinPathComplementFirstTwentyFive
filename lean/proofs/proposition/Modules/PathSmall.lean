import PathWitness

open Equiv

theorem path_empty_edges {n : ℕ} (hn : n ≤ 2) (u v : Fin n) : ¬ pathCoEdge u v := by
  have hu := u.isLt
  have hv := v.isLt
  unfold pathCoEdge
  omega

theorem path_minimum_of_no_edges {n : ℕ} (hn : n ≤ 2) : pathCoMinimum n 0 := by
  refine ⟨⟨fun _ => 1, ⟨fun _ _ _ => rfl, ?_⟩, ?_⟩, fun _ _ => Nat.zero_le _⟩
  · intro v u w hu _
    exact (path_empty_edges hn v u hu).elim
  · have comp : Nat.card (Quot (@pathCoEdge n)) = n :=
      checked_quotient_card id id (fun u v h => (path_empty_edges hn u v h).elim)
        (fun _ => rfl) (fun _ => rfl)
    have iso : Nat.card {v : Fin n // ∀ u, ¬ pathCoEdge v u} = n := by
      let isoEquiv : {v : Fin n // ∀ u, ¬ pathCoEdge v u} ≃ Fin n :=
        ⟨Subtype.val, fun v => ⟨v, path_empty_edges hn v⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr isoEquiv, Nat.card_fin]
    have arcEmpty : IsEmpty (pathCoArc n) := ⟨fun d => path_empty_edges hn _ _ d.property⟩
    have qc : Nat.card (Quot (fun d e : pathCoArc n => e.val = (d.val.2, (1 : Perm (Fin n)) d.val.1))) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun q => arcEmpty.false q.out⟩)
    unfold pathCoFaces
    rw [qc, iso, comp, Nat.card_eq_zero.mpr (Or.inl arcEmpty)]
    push_cast
    ring

theorem path_components_three : Nat.card (Quot (@pathCoEdge 3)) = 2 := by
  let code : Fin 3 → Fin 2 := fun v => if v = 1 then 1 else 0
  let rep : Fin 2 → Fin 3 := ![0, 1]
  apply checked_quotient_card code rep
  · decide
  · decide
  · intro a
    have all : ∀ v, rep (code v) = v ∨ pathCoEdge (rep (code v)) v := by decide
    exact (all a).elim (congrArg _) Quot.sound

theorem path_components_four : Nat.card (Quot (@pathCoEdge 4)) = 1 := by
  apply checked_quotient_card (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 4))
  · intro _ _ _; rfl
  · intro i; exact Subsingleton.elim _ _
  · intro v
    have all : ∀ v : Fin 4, v = 0 ∨ pathCoEdge 0 v ∨ ∃ w, pathCoEdge 0 w ∧ pathCoEdge w v := by decide
    rcases all v with rfl | hv | ⟨w, h0, hv⟩
    · rfl
    · exact Quot.sound hv
    · exact (Quot.sound h0).trans (Quot.sound hv)

theorem path_isolated_three : Nat.card {v : Fin 3 // ∀ u, ¬ pathCoEdge v u} = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem path_isolated_four : Nat.card {v : Fin 4 // ∀ u, ¬ pathCoEdge v u} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide
