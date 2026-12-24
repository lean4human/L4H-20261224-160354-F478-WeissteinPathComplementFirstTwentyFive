import PathWitness

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   The exhaustive obstruction is adapted from L-sky, Open Math Agents PR 302905.
   The source is licensed under the Apache License, Version 2.0. -/

namespace PathSmallSearch

open Equiv Equiv.Perm

variable {n : ℕ}

def adjb (u v : Fin n) : Bool := decide (pathCoEdge u v)

lemma adj_iff (u v : Fin n) : pathCoEdge u v ↔ adjb u v = true := by
  simp [adjb]

/-- Bit `100 v + 10 a + b` records the decision at a vertex of order at most ten. -/
def bit (s : ℕ) (v a b : Fin n) : Bool := s.testBit (100 * v.val + 10 * a.val + b.val)

def nxt (s : ℕ) (v a : Fin n) : Option (Fin n) := (List.finRange n).find? (fun b => bit s v a b)

def closes (s : ℕ) (v a : Fin n) : ℕ → Fin n → Bool
  | 0, x => decide (x = a)
  | k + 1, x => decide (x = a) ||
      match nxt s v x with
      | some y => closes s v a k y
      | none => false

def deg (v : Fin n) : ℕ := if v.val = 0 ∨ v.val + 1 = n then n - 2 else n - 3

def clash (s : ℕ) (v a b : Fin n) : Bool :=
  (List.finRange n).any (fun c => (bit s v a c && decide (c ≠ b)) || (bit s v c b && decide (c ≠ a)))
    || closes s v a (deg v - 2) b

def add (s : ℕ) (v a b : Fin n) : Option ℕ :=
  if clash s v a b then none else some (s ||| 2 ^ (100 * v.val + 10 * a.val + b.val))

def search : List (Fin n × Fin n) → ℕ → Bool
  | [], _ => true
  | (u, v) :: r, s =>
    if (nxt s v u).isSome || !(adjb u v) then search r s
    else (List.finRange n).any (fun w => adjb w u && adjb v w &&
      match ((add s v u w).bind (fun s => add s w v u)).bind (fun s => add s u w v) with
      | some t => search r t
      | none => false)

def Agrees (σ : Fin n → Perm (Fin n)) (s : ℕ) : Prop := ∀ v a b, bit s v a b = true → σ v a = b

variable {σ : Fin n → Perm (Fin n)}

lemma nxt_sound {s : ℕ} (hs : Agrees σ s) {v a b : Fin n} (h : nxt s v a = some b) : σ v a = b :=
  hs v a b (List.find?_some (p := fun b => bit s v a b) h)

lemma closes_sound {s : ℕ} (hs : Agrees σ s) (v a : Fin n) :
    ∀ k x, closes s v a k x = true → ∃ j ≤ k, (σ v ^ j) x = a := by
  intro k
  induction k with
  | zero =>
    intro x h
    exact ⟨0, le_rfl, by simpa [closes] using h⟩
  | succ k ih =>
    intro x h
    simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · cases hn : nxt s v x with
      | none => simp [hn] at h
      | some y =>
        simp only [hn] at h
        obtain ⟨j, hj, e⟩ := ih y h
        refine ⟨j + 1, by omega, ?_⟩
        rw [pow_succ, Perm.mul_apply, nxt_sound hs hn, e]

def DegreeCount (n : ℕ) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter (fun u => adjb v u = true)).card = deg v

lemma card_support (hn : 5 ≤ n) (hd : DegreeCount n) (h : pathCoRotation n σ)
    (v : Fin n) : (σ v).support.card = deg v := by
  classical
  have eq : (σ v).support = Finset.univ.filter (fun u => adjb v u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_support, ← adj_iff]
    exact ⟨fun hmove => by by_contra hu; exact hmove (h.1 v u hu),
      path_rotation_moves hn h v u⟩
  rw [eq, hd v]

lemma vertex_cycle (hn : 5 ≤ n) (h : pathCoRotation n σ) (v : Fin n) : (σ v).IsCycle := by
  obtain ⟨a, _, _, ha, _⟩ := path_two_neighbors hn v
  refine ⟨a, path_rotation_moves hn h v a ha, fun u hm => h.2 v a u ha ?_⟩
  by_contra hu
  exact hm (h.1 v u hu)

lemma add_sound (hn : 5 ≤ n) (h10 : n ≤ 10) (hd : DegreeCount n) (h : pathCoRotation n σ) {s : ℕ} (hs : Agrees σ s) {v a b : Fin n}
    (ha : pathCoEdge v a) (e : σ v a = b) : ∃ t, add s v a b = some t ∧ Agrees σ t := by
  have hc : clash s v a b = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [clash, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨c, -, hc⟩ | hc
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 ((hs _ _ _ h1).symm.trans e)
      · exact h2 ((σ v).injective ((hs _ _ _ h1).trans e.symm))
    · obtain ⟨j, hj, ej⟩ := closes_sound hs v a _ _ hc
      have hm : σ v a ≠ a := path_rotation_moves hn h v a ha
      have hpow : (σ v ^ (j + 1)) a = a := by
        rw [pow_succ, Perm.mul_apply, e, ej]
      have h1 : σ v ^ (j + 1) = 1 :=
        (vertex_cycle hn h v).pow_eq_one_iff.2 ⟨a, hm, hpow⟩
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [(vertex_cycle hn h v).orderOf, card_support hn hd h] at h2
      have h3 := Nat.le_of_dvd (by omega) h2
      have h4 : 2 ≤ deg v := by unfold deg; split <;> omega
      omega
  refine ⟨s ||| 2 ^ (100 * v.val + 10 * a.val + b.val), by simp [add, hc], ?_⟩
  intro v' a' b' hb
  simp only [bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · exact hs _ _ _ hb
  · have hv := v.isLt
    have ha' := a.isLt
    have hb1 := b.isLt
    have hv' := v'.isLt
    have ha'' := a'.isLt
    have hb' := b'.isLt
    have e1 : v' = v := Fin.ext (by omega)
    have e2 : a' = a := Fin.ext (by omega)
    have e3 : b' = b := Fin.ext (by omega)
    rw [e1, e2, e3]
    exact e

lemma search_sound (hn : 5 ≤ n) (h10 : n ≤ 10) (hd : DegreeCount n) (h : pathCoRotation n σ)
    (tri : ∀ u v, pathCoEdge u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) :
    ∀ (l : List (Fin n × Fin n)) s, Agrees σ s → search l s = true := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons p r ih =>
    obtain ⟨u, v⟩ := p
    intro s hs
    rw [search]
    split
    · exact ih s hs
    · rename_i hc
      have huv : pathCoEdge u v := by
        rw [adj_iff]
        simp at hc
        exact hc.2
      have hvu := huv.symm
      have hvw := (edge_preserve h _ _).2 hvu
      obtain ⟨t1, t2⟩ := tri u v huv
      have hwu : pathCoEdge (σ v u) u := by
        have := (edge_preserve h _ _).2 hvw.symm
        rwa [t1] at this
      rw [List.any_eq_true]
      refine ⟨σ v u, List.mem_finRange _, ?_⟩
      obtain ⟨s1, a1, g1⟩ := add_sound hn h10 hd h hs hvu rfl
      obtain ⟨s2, a2, g2⟩ := add_sound hn h10 hd h g1 hvw.symm t1
      obtain ⟨s3, a3, g3⟩ := add_sound hn h10 hd h g2 hwu.symm t2
      simp only [a1, Option.bind_some, a2, a3, Bool.and_eq_true]
      exact ⟨⟨(adj_iff _ _).1 hwu, (adj_iff _ _).1 hvw⟩, ih s3 g3⟩

def orderTen : List (Fin 10 × Fin 10) :=
  [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (8, 6), (9, 6), (0, 4), (1, 4), (2, 4), (6, 4), (7, 4), (8, 4), (9, 4), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (0, 5), (1, 5), (2, 5), (3, 5), (7, 5), (8, 5), (9, 5), (0, 3), (1, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (9, 7), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (0, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2)]

def orderSeven : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun v => (List.finRange 7).map fun u => (u, v)

lemma degreeSeven : DegreeCount 7 := by unfold DegreeCount; decide +kernel
lemma degreeTen : DegreeCount 10 := by unfold DegreeCount; decide +kernel

lemma failsSeven : search orderSeven 0 = false := by decide +kernel
lemma failsTen : search orderTen 0 = false := by decide +kernel

lemma impossibleSeven {σ : Fin 7 → Perm (Fin 7)} (h : pathCoRotation 7 σ)
    (tri : ∀ u v, pathCoEdge u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) : False := by
  have ok := search_sound (by decide) (by decide) degreeSeven h tri orderSeven 0
    (fun v a b hb => by simp [bit] at hb)
  rw [failsSeven] at ok
  exact Bool.false_ne_true ok

lemma impossibleTen {σ : Fin 10 → Perm (Fin 10)} (h : pathCoRotation 10 σ)
    (tri : ∀ u v, pathCoEdge u v → σ (σ v u) v = u ∧ σ u (σ v u) = v) : False := by
  have ok := search_sound (by decide) (by decide) degreeTen h tri orderTen 0
    (fun v a b hb => by simp [bit] at hb)
  rw [failsTen] at ok
  exact Bool.false_ne_true ok

end PathSmallSearch
