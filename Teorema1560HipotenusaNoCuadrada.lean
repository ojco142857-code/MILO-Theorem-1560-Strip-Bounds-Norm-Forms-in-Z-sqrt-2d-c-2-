import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Teorema #1560 de MILO (`hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162`)

Extracto autocontenido en Lean 4.36.0 + Mathlib de la Sección 8.162
(`FORMAL_N3/HipotenusaNoCuadrada_C2_8_162.lean`, líneas 290–350).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_162

theorem hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162 :
    (∀ (u v δ H d y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 →
      y % 2 = 1 → ¬ (3 ∣ y) →
      10 * δ ^ 2 + 6 * δ + 1 ≤ H ∧
      53 ≤ H ∧
      (y = 1 → 53 ≤ d) ∧
      (d < 53 → 5 ≤ y ∧ 25 * d ≤ H) ∧
      (4 ∣ δ → 185 ≤ H ∧ (y = 1 → 185 ≤ d) ∧ (d < 185 → 5 ≤ y ∧ 25 * d ≤ H)) ∧
      (d < 10 * δ ^ 2 + 6 * δ + 1 → 5 ≤ y ∧ 25 * d ≤ H)) ∧
    (∀ (a b s t : ℤ),
      let d := a ^ 2 + b ^ 2
      let X := s ^ 2 - t ^ 2
      let Y := 2 * s * t
      let y := s ^ 2 + t ^ 2
      let ud := a * X - b * Y
      let δ := b * X + a * Y
      let u := ud - δ
      let v := ud + δ
      ud ^ 2 + δ ^ 2 = d * y ^ 2 ∧
      u ^ 2 + v ^ 2 = 2 * d * y ^ 2 ∧
      (a - b) * u = ((a - b) * s - (a + b) * t) ^ 2 - 2 * d * t ^ 2 ∧
      (a + b) * v = ((a + b) * s + (a - b) * t) ^ 2 - 2 * d * t ^ 2 ∧
      v ^ 2 - u ^ 2 = 4 * δ * ud) := by
  constructor
  · intro u v δ H d y hu hδ hu_odd hδ_even hv hv2u hH hH_dy hy_odd hy_not3
    have hu_ge : 2 * δ + 1 ≤ u := by omega
    have hud_ge : 3 * δ + 1 ≤ u + δ := by omega
    have hsq_ge : (3 * δ + 1) ^ 2 ≤ (u + δ) ^ 2 := Nat.pow_le_pow_left hud_ge 2
    have hH_lb : 10 * δ ^ 2 + 6 * δ + 1 ≤ H := by
      have hexp : (3 * δ + 1) ^ 2 + δ ^ 2 = 10 * δ ^ 2 + 6 * δ + 1 := by ring
      omega
    rcases hδ_even with ⟨m, hm⟩
    have hδ2 : 2 ≤ δ := by omega
    have hH53 : 53 ≤ H := by
      have hδ2_sq : 4 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ2 2; norm_num at this; exact this
      omega
    have hy_ge5_of_lt : ∀ B : ℕ, B ≤ H → d < B → 5 ≤ y ∧ 25 * d ≤ H := by
      intro B hBH hdB
      have hy_ne0 : y ≠ 0 := by intro h0; subst h0; simp at hH_dy; omega
      have hy_ne1 : y ≠ 1 := by intro h1; subst h1; simp at hH_dy; omega
      have hy_ne2 : y ≠ 2 := by omega
      have hy_ne3 : y ≠ 3 := by intro h3; subst h3; exact hy_not3 (by decide)
      have hy_ne4 : y ≠ 4 := by omega
      have hy5 : 5 ≤ y := by omega
      have hy25 : 25 ≤ y ^ 2 := by have := Nat.pow_le_pow_left hy5 2; norm_num at this; exact this
      have h25d : 25 * d ≤ H := by
        rw [hH_dy]; exact Nat.mul_le_mul_left d hy25 |> fun h => by linarith
      exact ⟨hy5, h25d⟩
    refine ⟨hH_lb, hH53, ?_, hy_ge5_of_lt 53 hH53, ?_, hy_ge5_of_lt (10 * δ ^ 2 + 6 * δ + 1) hH_lb⟩
    · intro hy1; subst hy1; simp at hH_dy; omega
    · intro ⟨k, hk⟩
      have hδ4 : 4 ≤ δ := by omega
      have hδ4_sq : 16 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ4 2; norm_num at this; exact this
      have hH185 : 185 ≤ H := by omega
      refine ⟨hH185, ?_, hy_ge5_of_lt 185 hH185⟩
      intro hy1; subst hy1; simp at hH_dy; omega
  · intro a b s t
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩

#print axioms hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162

end CuadradosMagicos3x3.Nivel3.Seccion8_162
