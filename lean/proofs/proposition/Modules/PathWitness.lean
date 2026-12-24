import PathBound

open Equiv Function

instance {n : ℕ} : DecidableRel (@pathCoEdge n) := fun u v => by
  unfold pathCoEdge
  infer_instance

noncomputable def tableRotation {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ v, Function.Injective (t v)) : Fin n → Equiv.Perm (Fin n) :=
  fun v => Equiv.ofBijective (t v) ⟨h v, Finite.injective_iff_surjective.mp (h v)⟩

theorem table_rotation_valid {n : ℕ} (t : Fin n → Fin n → Fin n)
    (h : ∀ v, Function.Injective (t v))
    (hf : ∀ v u, ¬ pathCoEdge v u → t v u=u)
    (hc : ∀ v u w, pathCoEdge v u → pathCoEdge v w →
      ∃ k : Fin n, (t v)^[k.val] u = w) :
    pathCoRotation n (tableRotation t h) := by
  refine ⟨hf,?_⟩
  intro v u w hu hw
  obtain ⟨k,hk⟩ := hc v u w hu hw
  have he : ((tableRotation t h v)^k.val) u=w := by
    rw [Perm.coe_pow]
    exact hk
  rw [← he]
  exact (Perm.SameCycle.refl _ _).pow_right

theorem checked_quotient_card {α : Type} {R : α → α → Prop} {m : ℕ}
    (code : α → Fin m) (rep : Fin m → α)
    (hi : ∀ a b, R a b → code a = code b)
    (hs : ∀ i, code (rep i)=i)
    (hr : ∀ a, Quot.mk R (rep (code a)) = Quot.mk R a) :
    Nat.card (Quot R) = m := by
  let f := Quot.lift code hi
  let p : Quot R ≃ Fin m :=
    { toFun := f
      invFun := fun i => Quot.mk R (rep i)
      left_inv := fun q => Quot.inductionOn q hr
      right_inv := hs }
  rw [Nat.card_congr p,Nat.card_fin]

theorem faceWalk_card {n m : ℕ} {s : Fin n → Equiv.Perm (Fin n)}
    (h : pathCoRotation n s)
    (code : pathCoArc n → Fin m) (rep : Fin m → pathCoArc n)
    (walk : pathCoArc n → ℕ)
    (hi : ∀ d, code (faceStep s h d)=code d)
    (hs : ∀ i, code (rep i)=i)
    (hr : ∀ d, ((faceStep s h)^ (walk d)) (rep (code d))=d) :
    Nat.card (Quot (fun d e : pathCoArc n => e.val=(d.val.2,s d.val.2 d.val.1)))=m := by
  apply checked_quotient_card code rep
  · intro a b hab
    have he : b=faceStep s h a := Subtype.ext hab
    rw [he,hi]
  · exact hs
  · intro d
    apply (sameFace_iff h _ _).2
    have hh := (Perm.SameCycle.refl (faceStep s h) (rep (code d))).pow_right (n := walk d)
    rw [hr d] at hh
    exact hh
