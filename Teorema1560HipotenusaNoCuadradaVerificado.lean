import Teorema1560HipotenusaNoCuadrada

/-!
# Teorema #1560 de MILO — Extensión estructural, optimalidad, refinamiento y testigos

Motores formales complementarios en Lean 4.36.0 + Mathlib para el Teorema `#1560`
(`hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162`):
1. `optimalidad_cotas_53_y_185_y_salto_y5`: testigos exactos que saturan `H = 53`, `H = 185`,
   `25 d = H = 125` (`d = 5, y = 5`) y `25 d = H = 1025` (`4 ∣ δ`, `d = 41, y = 5`).
2. `refinamiento_sin_no3_para_53_y_185`: demuestra que para las cotas fijas `53` y `185`
   la hipótesis `¬ (3 ∣ y)` es eliminable (`3 ∣ y → 6 ∣ δ ∧ 477 ≤ H`, y `4 ∣ δ → 12 ∣ δ ∧ 1665 ≤ H`).
3. `necesidad_hipotesis_teorema_1560`: testigos de necesidad de la franja `v < 2 u` (`H = 13`)
   y de `¬ (3 ∣ y)` para la cota cuadrática `d < 10 δ² + 6 δ + 1` (`H = 477 = 53 · 3²`).
4. `producto_normas_Zsqrt2d_y_testigos_gaussianos_1560`: identidad multiplicativa de norma
   en `ℤ[√(2 d)]` para el soporte compuesto `D = u v` e instanciaciones gaussianas exactas.
5. `teorema_1560_maestro`: síntesis unificada del Teorema `#1560` y todos los motores.
-/

namespace Teorema1560HipotenusaNoCuadradaVerificado

open CuadradosMagicos3x3.Nivel3.Seccion8_162

/-- Motor 1: Optimalidad exacta de las cotas `53`, `185` y del salto `y = 5`, `25 d = H`. -/
theorem optimalidad_cotas_53_y_185_y_salto_y5 :
    -- Saturación exacta H = 53 = 10·2² + 6·2 + 1 en (u=5, v=9, δ=2, d=53, y=1)
    (0 < 5 ∧ 0 < 2 ∧ 5 % 2 = 1 ∧ 2 ∣ 2 ∧ 9 = 5 + 2 * 2 ∧ 9 < 2 * 5 ∧
     53 = (5 + 2) ^ 2 + 2 ^ 2 ∧ 53 = 53 * 1 ^ 2 ∧ 10 * 2 ^ 2 + 6 * 2 + 1 = 53) ∧
    -- Saturación exacta H = 185 = 10·4² + 6·4 + 1 con 4 ∣ δ en (u=9, v=17, δ=4, d=185, y=1)
    (0 < 9 ∧ 0 < 4 ∧ 9 % 2 = 1 ∧ 4 ∣ 4 ∧ 17 = 9 + 2 * 4 ∧ 17 < 2 * 9 ∧
     185 = (9 + 4) ^ 2 + 4 ^ 2 ∧ 185 = 185 * 1 ^ 2 ∧ 10 * 4 ^ 2 + 6 * 4 + 1 = 185) ∧
    -- Saturación exacta del salto y = 5, 25 d = H en (u=9, v=13, δ=2, H=125, d=5, y=5)
    (0 < 9 ∧ 0 < 2 ∧ 9 % 2 = 1 ∧ 2 ∣ 2 ∧ 13 = 9 + 2 * 2 ∧ 13 < 2 * 9 ∧
     125 = (9 + 2) ^ 2 + 2 ^ 2 ∧ 125 = 5 * 5 ^ 2 ∧ 5 < 53 ∧ 25 * 5 = 125) ∧
    -- Saturación exacta del salto y = 5 bajo 4 ∣ δ en (u=23, v=39, δ=8, H=1025, d=41, y=5)
    (0 < 23 ∧ 0 < 8 ∧ 23 % 2 = 1 ∧ 4 ∣ 8 ∧ 39 = 23 + 2 * 8 ∧ 39 < 2 * 23 ∧
     1025 = (23 + 8) ^ 2 + 8 ^ 2 ∧ 1025 = 41 * 5 ^ 2 ∧ 41 < 185 ∧ 25 * 41 = 1025) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Motor 2: Refinamiento estructural — para las cotas `d < 53` y `4 ∣ δ → d < 185`,
    la hipótesis `¬ (3 ∣ y)` es innecesaria porque `3 ∣ y` fuerza `6 ∣ δ` (`H ≥ 477` si `y = 3`)
    y `12 ∣ δ` bajo `4 ∣ δ` (`H ≥ 1665` si `y = 3`). -/
theorem refinamiento_sin_no3_para_53_y_185
    (u v δ H d y : ℕ)
    (hu : 0 < u) (hδ : 0 < δ) (hu_odd : u % 2 = 1) (hδ_even : 2 ∣ δ)
    (hv : v = u + 2 * δ) (hv2u : v < 2 * u)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hH_dy : H = d * y ^ 2) (hy_odd : y % 2 = 1) :
    (3 ∣ y → 6 ∣ δ ∧ 3 ∣ u ∧ (y = 3 → 477 ≤ H ∧ 53 ≤ d)) ∧
    (d < 53 → 5 ≤ y ∧ 25 * d ≤ H) ∧
    (4 ∣ δ → d < 185 → 5 ≤ y ∧ 25 * d ≤ H) := by
  have h3_dvd : 3 ∣ y → 3 ∣ δ ∧ 3 ∣ u := by
    intro ⟨k, hk⟩
    have hH9 : 9 ∣ H := ⟨d * k ^ 2, by rw [hH_dy, hk]; ring⟩
    have hH3 : H % 3 = 0 := by
      rcases hH9 with ⟨m, hm⟩; omega
    have hsq3 : ∀ x : ℕ, (x ^ 2) % 3 = 0 ∨ (x ^ 2) % 3 = 1 := by
      intro x
      have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have h1 : (x ^ 2) % 3 = ((x % 3) * (x % 3)) % 3 := by rw [sq, Nat.mul_mod]
      rcases hx with h | h | h <;> rw [h] at h1 <;> norm_num at h1 <;> omega
    have h1 := hsq3 (u + δ)
    have h2 := hsq3 δ
    have hsum : ((u + δ) ^ 2 + δ ^ 2) % 3 = 0 := by rw [← hH]; exact hH3
    have hud3 : (u + δ) % 3 = 0 := by
      have : ((u + δ) ^ 2) % 3 = 0 := by omega
      have hx : (u + δ) % 3 = 0 ∨ (u + δ) % 3 = 1 ∨ (u + δ) % 3 = 2 := by omega
      have hmul : ((u + δ) ^ 2) % 3 = (((u + δ) % 3) * ((u + δ) % 3)) % 3 := by rw [sq, Nat.mul_mod]
      rcases hx with h | h | h <;> rw [h] at hmul <;> norm_num at hmul <;> omega
    have hδ3 : δ % 3 = 0 := by
      have : (δ ^ 2) % 3 = 0 := by omega
      have hx : δ % 3 = 0 ∨ δ % 3 = 1 ∨ δ % 3 = 2 := by omega
      have hmul : (δ ^ 2) % 3 = ((δ % 3) * (δ % 3)) % 3 := by rw [sq, Nat.mul_mod]
      rcases hx with h | h | h <;> rw [h] at hmul <;> norm_num at hmul <;> omega
    exact ⟨Nat.dvd_of_mod_eq_zero hδ3, Nat.dvd_of_mod_eq_zero (by omega)⟩
  have hpart1 : 3 ∣ y → 6 ∣ δ ∧ 3 ∣ u ∧ (y = 3 → 477 ≤ H ∧ 53 ≤ d) := by
    intro h3y
    rcases h3_dvd h3y with ⟨h3δ, h3u⟩
    have h6δ : 6 ∣ δ := by
      rcases hδ_even with ⟨a, ha⟩
      rcases h3δ with ⟨b, hb⟩
      exact ⟨b / 2, by omega⟩
    refine ⟨h6δ, h3u, ?_⟩
    intro hy3
    have hδ6 : 6 ≤ δ := by rcases h6δ with ⟨k, hk⟩; omega
    have hu15 : 15 ≤ u := by rcases h3u with ⟨k, hk⟩; omega
    have hud21 : 21 ≤ u + δ := by omega
    have hsq1 : 441 ≤ (u + δ) ^ 2 := by have := Nat.pow_le_pow_left hud21 2; norm_num at this; exact this
    have hsq2 : 36 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ6 2; norm_num at this; exact this
    have hH477 : 477 ≤ H := by omega
    rw [hy3] at hH_dy
    exact ⟨hH477, by omega⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro hd53
    have hne3 : y ≠ 3 := by
      intro hy3
      have := (hpart1 ⟨1, by omega⟩).2.2 hy3
      omega
    have hnot3_or : y % 2 = 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 3 ∧ y ≠ 4 := by
      have hu_ge : 2 * δ + 1 ≤ u := by omega
      have hδ2 : 2 ≤ δ := by rcases hδ_even with ⟨m, hm⟩; omega
      have hud7 : 7 ≤ u + δ := by omega
      have hH53 : 53 ≤ H := by
        have h1 : 49 ≤ (u + δ) ^ 2 := by have := Nat.pow_le_pow_left hud7 2; norm_num at this; exact this
        have h2 : 4 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ2 2; norm_num at this; exact this
        omega
      refine ⟨hy_odd, ?_, ?_, by omega, hne3, by omega⟩
      · intro h0; subst h0; simp at hH_dy; omega
      · intro h1; subst h1; simp at hH_dy; omega
    have hy5 : 5 ≤ y := by omega
    have hy25 : 25 ≤ y ^ 2 := by have := Nat.pow_le_pow_left hy5 2; norm_num at this; exact this
    exact ⟨hy5, by rw [hH_dy]; exact Nat.mul_le_mul_left d hy25 |> fun h => by linarith⟩
  · intro h4δ hd185
    have hne3 : y ≠ 3 := by
      intro hy3
      rcases h3_dvd ⟨1, by omega⟩ with ⟨h3δ, h3u⟩
      have h12δ : 12 ∣ δ := by
        rcases h4δ with ⟨a, ha⟩
        rcases h3δ with ⟨b, hb⟩
        exact ⟨b / 4, by omega⟩
      have hδ12 : 12 ≤ δ := by rcases h12δ with ⟨k, hk⟩; omega
      have hu27 : 27 ≤ u := by rcases h3u with ⟨k, hk⟩; omega
      have hud39 : 39 ≤ u + δ := by omega
      have hsq1 : 1521 ≤ (u + δ) ^ 2 := by have := Nat.pow_le_pow_left hud39 2; norm_num at this; exact this
      have hsq2 : 144 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ12 2; norm_num at this; exact this
      have hH1665 : 1665 ≤ H := by omega
      rw [hy3] at hH_dy
      omega
    have hδ4 : 4 ≤ δ := by rcases h4δ with ⟨k, hk⟩; omega
    have hud13 : 13 ≤ u + δ := by omega
    have hH185 : 185 ≤ H := by
      have h1 : 169 ≤ (u + δ) ^ 2 := by have := Nat.pow_le_pow_left hud13 2; norm_num at this; exact this
      have h2 : 16 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ4 2; norm_num at this; exact this
      omega
    have hy_ne0 : y ≠ 0 := by intro h0; subst h0; simp at hH_dy; omega
    have hy_ne1 : y ≠ 1 := by intro h1; subst h1; simp at hH_dy; omega
    have hy5 : 5 ≤ y := by omega
    have hy25 : 25 ≤ y ^ 2 := by have := Nat.pow_le_pow_left hy5 2; norm_num at this; exact this
    exact ⟨hy5, by rw [hH_dy]; exact Nat.mul_le_mul_left d hy25 |> fun h => by linarith⟩

/-- Motor 3: Necesidad de hipótesis — sin `v < 2 u` falla `53 ≤ H` (`H = 13`);
    sin `¬ (3 ∣ y)` falla la cota cuadrática `d < 10 δ² + 6 δ + 1 → 5 ≤ y ∧ 25 d ≤ H` (`H = 477`). -/
theorem necesidad_hipotesis_teorema_1560 :
    -- Testigo fuera de franja (u=1, v=5, δ=2, H=13, d=13, y=1): H = 13 < 53
    (0 < 1 ∧ 0 < 2 ∧ 1 % 2 = 1 ∧ 2 ∣ 2 ∧ 5 = 1 + 2 * 2 ∧ ¬ (5 < 2 * 1) ∧
     13 = (1 + 2) ^ 2 + 2 ^ 2 ∧ 13 = 13 * 1 ^ 2 ∧ 13 < 53) ∧
    -- Testigo con 3 ∣ y en la franja (u=15, v=27, δ=6, H=477, d=53, y=3):
    -- d = 53 < 397 = 10·6² + 6·6 + 1, pero y = 3 < 5 y 25·53 = 1325 > 477
    (0 < 15 ∧ 0 < 6 ∧ 15 % 2 = 1 ∧ 2 ∣ 6 ∧ 27 = 15 + 2 * 6 ∧ 27 < 2 * 15 ∧
     477 = (15 + 6) ^ 2 + 6 ^ 2 ∧ 477 = 53 * 3 ^ 2 ∧ 3 % 2 = 1 ∧
     53 < 10 * 6 ^ 2 + 6 * 6 + 1 ∧ 3 < 5 ∧ 477 < 25 * 53) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Motor 4: Producto de normas en `ℤ[√(2 d)]` para el soporte compuesto `D = u v`
    e instanciaciones gaussianas explícitas de `H = 53`, `H = 125` y `H = 185`. -/
theorem producto_normas_Zsqrt2d_y_testigos_gaussianos_1560 (a b s t : ℤ) :
    let d := a ^ 2 + b ^ 2
    let X := s ^ 2 - t ^ 2
    let Y := 2 * s * t
    let ud := a * X - b * Y
    let δ := b * X + a * Y
    let u := ud - δ
    let v := ud + δ
    let A1 := (a - b) * s - (a + b) * t
    let A2 := (a + b) * s + (a - b) * t
    -- Identidades multiplicativas de norma de discriminante 8 d para D = u v
    ((a ^ 2 - b ^ 2) * (u * v) = (A1 * A2 + 2 * d * t ^ 2) ^ 2 - 2 * d * (t * (A1 + A2)) ^ 2 ∧
     (a ^ 2 - b ^ 2) * (u * v) = (A1 * A2 - 2 * d * t ^ 2) ^ 2 - 2 * d * (t * (A1 - A2)) ^ 2) ∧
    -- Instanciaciones gaussianas exactas: (7,2,1,0) -> H=53; (1,2,2,-1) -> H=125; (13,4,1,0) -> H=185
    ((7 : ℤ) ^ 2 + 2 ^ 2 = 53 ∧ (1 : ℤ) ^ 2 + 2 ^ 2 = 5 ∧ (2 : ℤ) ^ 2 + (-1 : ℤ) ^ 2 = 5 ∧
     (1 * (2 ^ 2 - (-1) ^ 2) - 2 * (2 * 2 * (-1))) ^ 2 +
       (2 * (2 ^ 2 - (-1) ^ 2) + 1 * (2 * 2 * (-1))) ^ 2 = 125 ∧
     (13 : ℤ) ^ 2 + 4 ^ 2 = 185) := by
  dsimp
  exact ⟨⟨by ring, by ring⟩,
         ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Teorema Maestro `#1560`: unifica el Teorema `#1560` oficial de MILO con sus cuatro motores estructurales. -/
theorem teorema_1560_maestro :
    (∀ (u v δ H d y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 →
      y % 2 = 1 → ¬ (3 ∣ y) →
      10 * δ ^ 2 + 6 * δ + 1 ≤ H ∧ 53 ≤ H ∧ (y = 1 → 53 ≤ d) ∧
      (d < 53 → 5 ≤ y ∧ 25 * d ≤ H) ∧
      (4 ∣ δ → 185 ≤ H ∧ (y = 1 → 185 ≤ d) ∧ (d < 185 → 5 ≤ y ∧ 25 * d ≤ H)) ∧
      (d < 10 * δ ^ 2 + 6 * δ + 1 → 5 ≤ y ∧ 25 * d ≤ H)) ∧
    (∀ (a b s t : ℤ),
      let d := a ^ 2 + b ^ 2
      let ud := a * (s ^ 2 - t ^ 2) - b * (2 * s * t)
      let δ := b * (s ^ 2 - t ^ 2) + a * (2 * s * t)
      let u := ud - δ
      let v := ud + δ
      ud ^ 2 + δ ^ 2 = d * (s ^ 2 + t ^ 2) ^ 2 ∧
      u ^ 2 + v ^ 2 = 2 * d * (s ^ 2 + t ^ 2) ^ 2 ∧
      (a - b) * u = ((a - b) * s - (a + b) * t) ^ 2 - 2 * d * t ^ 2 ∧
      (a + b) * v = ((a + b) * s + (a - b) * t) ^ 2 - 2 * d * t ^ 2 ∧
      v ^ 2 - u ^ 2 = 4 * δ * ud) ∧
    (∀ (u v δ H d y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 →
      y % 2 = 1 →
      (d < 53 → 5 ≤ y ∧ 25 * d ≤ H) ∧ (4 ∣ δ → d < 185 → 5 ≤ y ∧ 25 * d ≤ H)) := by
  refine ⟨hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162.1,
          hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162.2,
          fun u v δ H d y hu hδ hu_odd hδ_even hv hv2u hH hH_dy hy_odd =>
            let h := refinamiento_sin_no3_para_53_y_185 u v δ H d y hu hδ hu_odd hδ_even hv hv2u hH hH_dy hy_odd
            ⟨h.2.1, h.2.2⟩⟩

#print axioms optimalidad_cotas_53_y_185_y_salto_y5
#print axioms refinamiento_sin_no3_para_53_y_185
#print axioms necesidad_hipotesis_teorema_1560
#print axioms producto_normas_Zsqrt2d_y_testigos_gaussianos_1560
#print axioms teorema_1560_maestro

end Teorema1560HipotenusaNoCuadradaVerificado
