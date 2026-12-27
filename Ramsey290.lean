import Mathlib
-- R(B_72, B_73) = 291. Witness found by Juan Luis Linares.
open Finset BigOperators

/-! The book Ramsey number R(B_72, B_73) is 291. Definitions. -/
namespace LibrosS1N

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of common red neighbours of x and y, counted. -/
def comRojo (rojo : V → V → Bool) (x y : V) : ℤ :=
  ((univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ rojo x z = true ∧ rojo y z = true)).card : ℤ)

/-- Number of common blue neighbours of x and y, counted. -/
def comAzul (rojo : V → V → Bool) (x y : V) : ℤ :=
  ((univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ rojo x z = false ∧ rojo y z = false)).card : ℤ)

/-! The witness on 290 vertices: two circulant blocks over Z_145. -/

def listaA : List ℕ := [1, 6, 8, 9, 15, 20, 22, 23, 24, 25, 26, 27, 28, 32, 35, 36, 38, 39, 41, 42, 45, 46, 47, 49, 50, 51, 54, 56, 58, 60, 61, 64, 66, 67, 69, 71, 74, 76, 78, 79, 81, 84, 85, 87, 89, 91, 94, 95, 96, 98, 99, 100, 103, 104, 106, 107, 109, 110, 113, 117, 118, 119, 120, 121, 122, 123, 125, 130, 136, 137, 139, 144]

def listaB : List ℕ := [0, 1, 2, 8, 9, 10, 12, 14, 18, 19, 20, 22, 24, 25, 28, 31, 34, 37, 39, 42, 43, 45, 49, 50, 51, 55, 56, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 81, 89, 90, 93, 94, 97, 100, 101, 102, 105, 106, 107, 109, 110, 111, 113, 116, 118, 122, 127, 128, 129, 132, 133, 134, 135, 137, 143]

/-- A list of residues as a number: bit x is set iff x is in the list. -/
def mascara (l : List ℕ) : ℕ := l.foldl (fun s x => s ||| (1 <<< x)) 0

/-- The same A and B as numbers; the reduced certificate proves that they encode the lists. -/
def mascaraA : ℕ := 23260405122645845728897393395104732683469634
def mascaraB : ℕ := 11407461674990683186368394818431407875708679

def enA (d : ZMod 145) : Bool := Nat.testBit mascaraA d.val
def enB (d : ZMod 145) : Bool := Nat.testBit mascaraB d.val

/-- Vertex = (residue, block). Block 1 (false): red iff the difference is in A. Block 2 (true): the complement.
    Cross edges: red iff (residue in block 2) - (residue in block 1) is in B. -/
def rojoW (p q : ZMod 145 × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => enA (q.1 - p.1)
  | false, true  => enB (q.1 - p.1)
  | true,  false => enB (p.1 - q.1)
  | true,  true  => decide (q.1 ≠ p.1) && !enA (q.1 - p.1)

/-- Autocorrelation of A and of B at d, counted. -/
def cA (d : ZMod 145) : ℕ := (univ.filter (fun x : ZMod 145 => enA x = true ∧ enA (x + d) = true)).card
def cB (d : ZMod 145) : ℕ := (univ.filter (fun x : ZMod 145 => enB x = true ∧ enB (x + d) = true)).card

end LibrosS1N

open LibrosS1N

theorem comRojo_suma' {V : Type} [Fintype V] [DecidableEq V] (rojo : V → V → Bool) (x y : V) :
    comRojo rojo x y = ∑ z, (if z ≠ x ∧ z ≠ y ∧ rojo x z = true ∧ rojo y z = true then (1:ℤ) else 0) := by
  unfold comRojo; rw [Finset.card_filter]; push_cast; rfl

theorem comAzul_suma' {V : Type} [Fintype V] [DecidableEq V] (rojo : V → V → Bool) (x y : V) :
    comAzul rojo x y = ∑ z, (if z ≠ x ∧ z ≠ y ∧ rojo x z = false ∧ rojo y z = false then (1:ℤ) else 0) := by
  unfold comAzul; rw [Finset.card_filter]; push_cast; rfl

/-- A symmetry of the colouring preserves the number of common red neighbours. -/
theorem comRojo_inv {V : Type} [Fintype V] [DecidableEq V] (rojo : V → V → Bool) (σ : V ≃ V)
    (hσ : ∀ x y, rojo (σ x) (σ y) = rojo x y) (x y : V) :
    comRojo rojo (σ x) (σ y) = comRojo rojo x y := by
  rw [comRojo_suma', comRojo_suma']
  apply Fintype.sum_equiv σ.symm
  intro z
  have h1 : rojo (σ x) z = rojo x (σ.symm z) := by rw [← hσ x (σ.symm z)]; simp
  have h2 : rojo (σ y) z = rojo y (σ.symm z) := by rw [← hσ y (σ.symm z)]; simp
  have e1 : (z ≠ σ x) ↔ (σ.symm z ≠ x) := by rw [ne_eq, ne_eq, Equiv.symm_apply_eq]
  have e2 : (z ≠ σ y) ↔ (σ.symm z ≠ y) := by rw [ne_eq, ne_eq, Equiv.symm_apply_eq]
  simp only [h1, h2, e1, e2]

/-- The same for common blue neighbours. -/
theorem comAzul_inv {V : Type} [Fintype V] [DecidableEq V] (rojo : V → V → Bool) (σ : V ≃ V)
    (hσ : ∀ x y, rojo (σ x) (σ y) = rojo x y) (x y : V) :
    comAzul rojo (σ x) (σ y) = comAzul rojo x y := by
  rw [comAzul_suma', comAzul_suma']
  apply Fintype.sum_equiv σ.symm
  intro z
  have h1 : rojo (σ x) z = rojo x (σ.symm z) := by rw [← hσ x (σ.symm z)]; simp
  have h2 : rojo (σ y) z = rojo y (σ.symm z) := by rw [← hσ y (σ.symm z)]; simp
  have e1 : (z ≠ σ x) ↔ (σ.symm z ≠ x) := by rw [ne_eq, ne_eq, Equiv.symm_apply_eq]
  have e2 : (z ≠ σ y) ↔ (σ.symm z ≠ y) := by rw [ne_eq, ne_eq, Equiv.symm_apply_eq]
  simp only [h1, h2, e1, e2]

/-- Translate both blocks by k. -/
def tras (k : ZMod 145) : (ZMod 145 × Bool) ≃ (ZMod 145 × Bool) :=
  (Equiv.addRight k).prodCongr (Equiv.refl Bool)

theorem rojoW_tras (k : ZMod 145) (p q : ZMod 145 × Bool) : rojoW (tras k p) (tras k q) = rojoW p q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  cases b <;> cases e <;> simp [rojoW, tras]

theorem enA_sim : ∀ d : ZMod 145, enA (-d) = enA d := by decide +kernel

theorem rojoW_sim (p q : ZMod 145 × Bool) : rojoW p q = rojoW q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : enA (c - a) = enA (a - c) := by rw [← neg_sub, enA_sim]
  by_cases hca : c = a
  · subst hca; cases b <;> cases e <;> simp [rojoW]
  · have hac : ¬ a = c := fun h => hca h.symm
    cases b <;> cases e <;> simp [rojoW, h, hca, hac]

/-- Reduced certificate: 144 counted inequalities (|A| = |B| = 72) and total slack 72. -/
theorem certificado_reducido_290 :
    mascaraA = mascara listaA ∧ mascaraB = mascara listaB
    ∧ (∀ d : ZMod 145, enA (-d) = enA d) ∧ enA 0 = false
    ∧ (univ.filter (fun x : ZMod 145 => enA x = true)).card = 72
    ∧ (univ.filter (fun x : ZMod 145 => enB x = true)).card = 72
    ∧ (∀ d : ZMod 145, d ≠ 0 → cA d + cB d + (if enA d = true then 1 else 0) ≤ 72)
    ∧ (∑ d ∈ univ.erase (0 : ZMod 145), ((72 : ℤ) - (if enA d = true then 1 else 0) - cA d - cB d)) = 72 := by
  decide +kernel

theorem base_290 : ∀ b : Bool, ∀ q : ZMod 145 × Bool, q ≠ (0, b) →
    (rojoW (0, b) q = true → comRojo rojoW (0, b) q ≤ 71)
    ∧ (rojoW (0, b) q = false → comAzul rojoW (0, b) q ≤ 72) := by
  decide +kernel

/-- The full witness: the colouring of K_290 is symmetric, no red edge has 72 common red neighbours
    (no red B_72) and no blue edge has 73 common blue neighbours (no blue B_73). -/
theorem testigo_290 :
    Fintype.card (ZMod 145 × Bool) = 290
    ∧ (∀ p q : ZMod 145 × Bool, rojoW p q = rojoW q p)
    ∧ (∀ p q : ZMod 145 × Bool, p ≠ q →
        (rojoW p q = true → comRojo rojoW p q ≤ 71) ∧ (rojoW p q = false → comAzul rojoW p q ≤ 72)) := by
  refine ⟨by simp, rojoW_sim, ?_⟩
  intro p q hpq
  have hp : tras (-p.1) p = (0, p.2) := by
    obtain ⟨a, b⟩ := p; simp [tras]
  have hq : tras (-p.1) q ≠ (0, p.2) := by
    rw [← hp]; exact fun h => hpq ((tras (-p.1)).injective h).symm
  have b := base_290 p.2 (tras (-p.1) q) hq
  rw [← hp, comRojo_inv rojoW (tras (-p.1)) (rojoW_tras (-p.1)),
    comAzul_inv rojoW (tras (-p.1)) (rojoW_tras (-p.1)), rojoW_tras] at b
  exact b

/- The upper bound of Rousseau and Sheehan, here proved for 291 vertices.
   The diagonal of the input coloring is ignored. -/
namespace Upper290
variable {V : Type} [Fintype V] [DecidableEq V]
def s (r : V → V → Bool) (i j : V) : ℤ :=
  if i = j then 0 else if r i j then 1 else -1

def x (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

theorem entry (r : V → V → Bool) (hs : ∀ i j, r i j = r j i)
    (i j : V) (h : i ≠ j) :
    4 * (if r i j then comRojo r i j else comAzul r i j) =
    (Fintype.card V : ℤ) - 4 + s r i j * (x r i + x r j) + ∑ k, s r i k * s r j k := by
  have H : 4 * (if r i j then comRojo r i j else comAzul r i j) =
      ∑ k, ((1:ℤ) - (if k = i then 2 else 0) - (if k = j then 2 else 0)
       + s r i j * (s r i k + s r j k) + s r i k * s r j k) := by
    rw [comRojo_suma', comAzul_suma']
    cases e : r i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _
    all_goals
      by_cases a : k = i
      · subst k
        simp [s, h, h.symm, hs j i, e]
      by_cases b : k = j
      · subst k
        simp [s, h, h.symm, e]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, h, a, b, Ne.symm a, Ne.symm b, e, u, v]
  rw [H, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← Finset.mul_sum, sum_add_distrib]
  simp [x]
  ring

theorem force {V : Type} [Fintype V] [LinearOrder V] (hn : Fintype.card V = 291)
    (r : V → V → Bool) (hs : ∀ i j, r i j = r j i) :
    ∃ i j, i ≠ j ∧ ((r i j = true ∧ 72 ≤ comRojo r i j) ∨
                       (r i j = false ∧ 73 ≤ comAzul r i j)) := by
  by_contra! bad
  have symS (i j : V) : s r i j = s r j i := by
    unfold s
    by_cases a : i = j
    · simp [a]
    simp [hs i j, a, Ne.symm a]
  have bound (i j : V) :
      (∑ k, s r i k * s r j k) + s r i j * x r i + s r j i * x r j + 2 * s r i j + 1
        ≤ if i = j then 291 else 0 := by
    by_cases ij : i = j
    · subst j
      have sq (k : V) : s r i k * s r i k = (1:ℤ) - (if k = i then 1 else 0) := by
        by_cases a : k = i
        · simp [a, s]
        cases b : r i k <;> simp [s, b, a, Ne.symm a]
      simp_rw [sq]
      rw [sum_sub_distrib]
      simp [s, hn]
    rw [if_neg ij, symS j i]
    have a := entry r hs i j ij
    rw [hn] at a
    have b := bad i j ij
    cases e : r i j <;> simp [s, ij, e] at a b ⊢ <;> linarith
  have total := Finset.sum_le_sum (s := univ) (fun i _ =>
    Finset.sum_le_sum (s := univ) (fun j _ => bound i j))
  have col (i : V) : ∑ j, s r j i = x r i := by
    unfold x
    exact sum_congr rfl (fun j _ => symS j i)
  have gram : (∑ i, ∑ j, ∑ k, s r i k * s r j k) = ∑ k, x r k * x r k := by
    calc
      _ = ∑ i, ∑ k, s r i k * x r k := by
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp_rw [← Finset.mul_sum, col]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← Finset.sum_mul, col]
  have left : (∑ i, ∑ j, s r i j * x r i) = ∑ i, x r i * x r i := by
    simp_rw [← Finset.sum_mul]
    rfl
  have right : (∑ i, ∑ j, s r j i * x r j) = ∑ i, x r i * x r i := by
    rw [sum_comm]
    exact left
  simp only [sum_add_distrib, gram, left, right, ← Finset.mul_sum, sum_ite_eq,
    mem_univ, ↓reduceIte, sum_const, card_univ, hn, nsmul_eq_mul] at total
  have z : ∑ i, (3 * (x r i * x r i) + 2 * x r i) = 0 := by
    apply le_antisymm
    · rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      norm_num at total
      unfold x at total ⊢
      linarith
    apply sum_nonneg
    intro i _
    rcases le_or_gt 0 (x r i) with a | a
    · nlinarith
    have : x r i ≤ -1 := by omega
    nlinarith
  have zero (i : V) : x r i = 0 := by
    have nz (j : V) (_ : j ∈ univ) : 0 ≤ 3 * (x r j * x r j) + 2 * x r j := by
      rcases le_or_gt 0 (x r j) with a | a
      · nlinarith
      have : x r j ≤ -1 := by omega
      nlinarith
    have p := (sum_eq_zero_iff_of_nonneg nz).mp z i (mem_univ i)
    rcases lt_trichotomy (x r i) 0 with a | a | a
    · have : x r i ≤ -1 := by omega
      nlinarith
    · exact a
    · nlinarith
  let f (i j : V) : ℤ := if i < j ∧ r i j = true then 1 else 0
  have each (i j : V) : s r i j = 2 * f i j + 2 * f j i - 1 + (if j = i then 1 else 0) := by
    rcases lt_trichotomy i j with a | a | a
    · cases b : r i j <;> simp [f, s, hs j i, a, a.ne, a.ne', b, not_lt.mpr a.le]
    · simp [a, s, f]
    · cases b : r i j <;> simp [f, s, hs j i, a, a.ne, a.ne', b, not_lt.mpr a.le]
  have parity : (∑ i, ∑ j, s r i j) = 0 := by
    change ∑ i, x r i = 0
    simp [zero]
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  simp only [each, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, flip,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, hn, nsmul_eq_mul] at parity
  norm_num at parity
  omega
end Upper290
theorem ramsey_B72_B73_eq_291 :
    (Fintype.card (ZMod 145 × Bool) = 290
    ∧ (∀ p q, rojoW p q = rojoW q p)
    ∧ (∀ p q, p ≠ q →
        (rojoW p q = true → comRojo rojoW p q ≤ 71) ∧
        (rojoW p q = false → comAzul rojoW p q ≤ 72))) ∧
    (∀ r : Fin 291 → Fin 291 → Bool, (∀ i j, r i j = r j i) →
      ∃ i j, i ≠ j ∧ ((r i j = true ∧ 72 ≤ comRojo r i j) ∨
                       (r i j = false ∧ 73 ≤ comAzul r i j))) := by
  exact ⟨testigo_290, Upper290.force (Fintype.card_fin 291)⟩
