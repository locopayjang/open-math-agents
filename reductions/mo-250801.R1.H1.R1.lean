import OMAReductions.R_mo_250801_R1

namespace OMA.R_mo_250801_R1_H1_R1

/-- Universality of six classical quaternary forms. For each allowed k the
parity choice e and the determinant equation determine a unique form.
The Conway–Schneeberger fifteen theorem reduces this to representing 1–15. -/
def H1 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ e d : ℤ,
    (e = 0 ∨ e = 1) → 2 * d - e ^ 2 = k → ∀ n : ℕ, 0 < n →
    ∃ z w u v : ℤ, z ^ 2 + k * w ^ 2 +
      (2 * u ^ 2 + 2 * e * u * v + d * v ^ 2) = (n : ℤ)

/-- Residual primitive pairs with neither coefficient represented by the
second binary form. The original norm-pair exclusion is retained. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ p q : ℕ,
    0 < p → 0 < q → Squarefree p → Squarefree q →
    (∀ m : ℕ, 1 < m → m ∣ p → ¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = (m : ℤ)) →
    (∀ m : ℕ, 1 < m → m ∣ q → ¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = (m : ℤ)) →
    (¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = ((p * q : ℕ) : ℤ)) →
    (¬ ∃ e d s t : ℤ, (e = 0 ∨ e = 1) ∧ 2 * d - e ^ 2 = k ∧
      2 * s ^ 2 + 2 * e * s * t + d * t ^ 2 = (p : ℤ)) →
    (¬ ∃ e d s t : ℤ, (e = 0 ∨ e = 1) ∧ 2 * d - e ^ 2 = k ∧
      2 * s ^ 2 + 2 * e * s * t + d * t ^ 2 = (q : ℤ)) →
    ∃ x y z w r s : ℤ, x ^ 2 + k * y ^ 2 +
      (p : ℤ) * (z ^ 2 + k * w ^ 2) + (q : ℤ) * (r ^ 2 + k * s ^ 2) =
      (p : ℤ) * q

theorem main : H1 → H2 → OMA.R_mo_250801_R1.H1 := by
  intro universal residual k hk
  let represented (n : ℕ) := ∃ e d s t : ℤ, (e = 0 ∨ e = 1) ∧ 2 * d - e ^ 2 = k ∧
    2 * s ^ 2 + 2 * e * s * t + d * t ^ 2 = (n : ℤ)
  -- The binary Gram determinant identity absorbs a represented coefficient.
  have lift (p q : ℕ) (hp : represented p) (hq : 0 < q) :
      ∃ x y z w : ℤ, x ^ 2 + k * y ^ 2 + (p : ℤ) * (z ^ 2 + k * w ^ 2) =
        (p : ℤ) * q := by
    obtain ⟨e, d, s, t, he, hdet, hp⟩ := hp
    obtain ⟨z, w, u, v, hq⟩ := universal k hk e d he hdet q hq
    refine ⟨2 * s * u + e * (s * v + t * u) + d * t * v, s * v - t * u, z, w, ?_⟩
    rw [← hq, ← hp, ← hdet]
    ring
  have pair (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (sp : Squarefree p) (sq : Squarefree q)
      (pp : ∀ m : ℕ, 1 < m → m ∣ p → ¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = (m : ℤ))
      (pq : ∀ m : ℕ, 1 < m → m ∣ q → ¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = (m : ℤ))
      (pn : ¬ ∃ x y : ℤ, x ^ 2 + k * y ^ 2 = ((p * q : ℕ) : ℤ)) :
      ∃ x y z w r s : ℤ, x ^ 2 + k * y ^ 2 + (p : ℤ) * (z ^ 2 + k * w ^ 2) +
        (q : ℤ) * (r ^ 2 + k * s ^ 2) = (p : ℤ) * q := by
    by_cases h : represented p
    · obtain ⟨x, y, z, w, h⟩ := lift p q h hq
      exact ⟨x, y, z, w, 0, 0, by simpa using h⟩
    by_cases g : represented q
    · obtain ⟨x, y, r, s, g⟩ := lift q p g hp
      exact ⟨x, y, 0, 0, r, s, by simpa [mul_comm] using g⟩
    exact residual k hk p q hp hq sp sq pp pq pn h g
  intro a b c ha hb hc unit sa sb sc pa pb pc noPair
  rcases unit with rfl | rfl | rfl
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair b c hb hc sb sc pb pc noPair.2.1
    refine ⟨x, y, z, w, r, s, ?_⟩
    change (1 : ℤ) * (x ^ 2 + k * y ^ 2) + (b : ℤ) * (z ^ 2 + k * w ^ 2) +
      (c : ℤ) * (r ^ 2 + k * s ^ 2) = 1 * (b : ℤ) * c
    simpa only [one_mul] using h
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair c a hc ha sc sa pc pa noPair.2.2
    refine ⟨r, s, x, y, z, w, ?_⟩
    change (a : ℤ) * (r ^ 2 + k * s ^ 2) + 1 * (x ^ 2 + k * y ^ 2) +
      (c : ℤ) * (z ^ 2 + k * w ^ 2) = (a : ℤ) * 1 * c
    linear_combination h
  · obtain ⟨x, y, z, w, r, s, h⟩ := pair a b ha hb sa sb pa pb noPair.1
    refine ⟨z, w, r, s, x, y, ?_⟩
    change (a : ℤ) * (z ^ 2 + k * w ^ 2) + (b : ℤ) * (r ^ 2 + k * s ^ 2) +
      1 * (x ^ 2 + k * y ^ 2) = (a : ℤ) * b * 1
    linear_combination h

end OMA.R_mo_250801_R1_H1_R1
