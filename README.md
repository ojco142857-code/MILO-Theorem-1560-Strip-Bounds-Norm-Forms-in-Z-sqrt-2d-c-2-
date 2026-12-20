# Teorema #1560 de MILO — Hipotenusa no cuadrada en `c = 2`: cotas en la franja `u < v < 2u`, salto `y ≥ 5` y formas de norma en `ℤ[√(2d)]`

**Proyecto MILO — Cuadrados Mágicos 3×3 de Cuadrados**
**Autor:** Guillermo Antonio Rojas Avilés · Honda, Tolima, Colombia · https://cuadradosmagicos3x3.com/
**Identificador formal:** `hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162` (Sección `8.162`, `FORMAL_N3/HipotenusaNoCuadrada_C2_8_162.lean`, líneas `290–350`)
**Fecha de empaquetado:** 2026-12-20 (hora local de Honda, Tolima)

---

## Resumen científico (Español)

En el problema abierto de los cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad), el Proyecto MILO cerró previamente los niveles $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) y concentra su análisis estructural en el nivel triprimo $N_3$ ($\omega(E) = 3$). Dentro de la rama `c = 2` con soporte compuesto impar $D = u v$ ($v = u + 2\delta$, $\delta > 0$ par) e hipotenusa no cuadrada $H = (u + \delta)^2 + \delta^2 = d y^2$, el **Teorema `#1560` de MILO** establece dos resultados acoplados:

1. **Cotas estrictas en la franja $u < v < 2u$ y salto forzado $y \ge 5$:** bajo $u$ impar, $2 \mid \delta$, $v = u + 2\delta < 2u$, $H = (u + \delta)^2 + \delta^2 = d y^2$, $y$ impar y $3 \nmid y$:
   - $H \ge 10\delta^2 + 6\delta + 1 \ge 53$;
   - si $y = 1$, entonces $d \ge 53$; si $d < 53$, entonces $y \ge 5$ y $H \ge 25 d$;
   - si $4 \mid \delta$, entonces $H \ge 185$, ($y = 1 \implies d \ge 185$) y ($d < 185 \implies y \ge 5 \land H \ge 25 d$);
   - en general, si $d < 10\delta^2 + 6\delta + 1$, entonces $y \ge 5$ y $H \ge 25 d$.
2. **Parametrización gaussiana exacta y formas de norma en $\mathbb{Z}[\sqrt{2d}]$:** para todo $(a, b, s, t) \in \mathbb{Z}^4$ con $d = a^2 + b^2$, $y = s^2 + t^2$, $X = s^2 - t^2$, $Y = 2st$, $u + \delta = aX - bY$, $\delta = bX + aY$, $u = (u+\delta) - \delta$, $v = (u+\delta) + \delta$:
   - $(u + \delta)^2 + \delta^2 = d y^2$, $u^2 + v^2 = 2 d y^2$, $v^2 - u^2 = 4 \delta (u + \delta)$;
   - $(a - b) u = \bigl((a - b) s - (a + b) t\bigr)^2 - 2 d t^2$ y $(a + b) v = \bigl((a + b) s + (a - b) t\bigr)^2 - 2 d t^2$.

### Motores estructurales adicionales en `Teorema1560HipotenusaNoCuadradaVerificado.lean`

- **`optimalidad_cotas_53_y_185_y_salto_y5`:** testigos exactos que saturan $H = 53$ en $(5, 9, 2, 53, 53, 1)$, $H = 185$ en $(9, 17, 4, 185, 185, 1)$, el salto $y = 5, 25 d = H = 125$ en $(9, 13, 2, 125, 5, 5)$ y bajo $4 \mid \delta$ el salto $y = 5, 25 d = H = 1025$ en $(23, 39, 8, 1025, 41, 5)$.
- **`refinamiento_sin_no3_para_53_y_185`:** demuestra que para las cotas fijas $d < 53$ y ($4 \mid \delta \implies d < 185$) la hipótesis $3 \nmid y$ es eliminable, pues $3 \mid y \implies 6 \mid \delta \land 3 \mid u \land (y = 3 \implies H \ge 477 \land d \ge 53)$, y con $4 \mid \delta$ se obtiene $12 \mid \delta \land (y = 3 \implies H \ge 1665 \land d \ge 185)$.
- **`necesidad_hipotesis_teorema_1560`:** demuestra la necesidad estricta de $v < 2u$ (testigo $(1, 5, 2, 13, 13, 1)$ con $H = 13 < 53$) y de $3 \nmid y$ para la cota cuadrática $d < 10\delta^2 + 6\delta + 1$ (testigo $(15, 27, 6, 477, 53, 3)$ con $53 < 397$ pero $y = 3 < 5$).
- **`producto_normas_Zsqrt2d_y_testigos_gaussianos_1560`:** identidades multiplicativas de norma de discriminante $8d$ para el soporte compuesto $D = uv$, junto con instanciaciones gaussianas explícitas para $H = 53, 125, 185$.
- **`teorema_1560_maestro`:** síntesis unificada del Teorema `#1560` y su refinamiento.

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente las cotas inferiores de la franja $u < v < 2u$, el salto $y \ge 5$ y las formas de norma en $\mathbb{Z}[\sqrt{2d}]$ para la hipotenusa no cuadrada en `c = 2`. No cierra globalmente el nivel $N_3$ ni el problema $9/9$ con $\omega(E) \ge 4$.

---

## Scientific Summary (English)

Within the strictly positive $3 \times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 equal magic sums, primitivity), **Theorem `#1560` of MILO** (`hipotenusa_no_cuadrada_parametrizacion_norma_y_franja_c2_8_162`, Section `8.162`) certifies two coupled results for the non-square hypotenuse $H = (u + \delta)^2 + \delta^2 = d y^2$ in the odd composite support branch `c = 2` ($D = u v$, $v = u + 2\delta$, $\delta > 0$ even):

1. **Sharp strip bounds in $u < v < 2u$ and forced jump $y \ge 5$:** $H \ge 10\delta^2 + 6\delta + 1 \ge 53$, $d < 53 \implies y \ge 5 \land H \ge 25 d$, and under $4 \mid \delta$, $H \ge 185$ and $d < 185 \implies y \ge 5 \land H \ge 25 d$.
2. **Exact Gaussian parameterization and norm forms in $\mathbb{Z}[\sqrt{2d}]$:** $(u+\delta)^2 + \delta^2 = d y^2$, $u^2 + v^2 = 2 d y^2$, $(a-b)u = ((a-b)s - (a+b)t)^2 - 2 d t^2$, $(a+b)v = ((a+b)s + (a-b)t)^2 - 2 d t^2$, and $v^2 - u^2 = 4\delta(u+\delta)$.

The verified Lake target `Teorema1560HipotenusaNoCuadradaVerificado.lean` adds sharpness witnesses (`H = 53, 185, 125, 1025`), a refinement eliminating `¬ (3 ∣ y)` for the fixed thresholds `53` and `185`, hypothesis-necessity witnesses (`H = 13` and `H = 477`), and multiplicative norm identities in $\mathbb{Z}[\sqrt{2d}]$ for $D = u v$.

---

## Contenido del paquete (12 archivos exactos)

| Archivo | Descripción |
|---|---|
| `Articulo_Cientifico_Teorema_1560.pdf` / `.tex` | Artículo científico A4 (márgenes 2.5 cm, `Overfull \hbox = 0`). |
| `Demostracion_Completa_Teorema_1560.pdf` / `.tex` | Demostración completa paso a paso A4 (márgenes 2.5 cm, `Overfull \hbox = 0`). |
| `Teorema1560HipotenusaNoCuadrada.lean` | Extracto puro del Teorema `#1560` en Lean 4.36.0 + Mathlib. |
| `Teorema1560HipotenusaNoCuadradaVerificado.lean` | Motores estructurales, refinamiento, testigos y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal (`EXIT_CODE = 0`, `0 sorry`, axiomas estándar). |
| `verificacion_lean_registro.txt` | Registro completo de compilación en serie (`LEAN_NUM_THREADS=1`, `-j 1`). |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible Lake / Lean 4.36.0 + Mathlib v4.36.0. |
| `README.md` | Documentación bilingüe Español/English. |

## Reproducción formal

```bash
LEAN_NUM_THREADS=1 lake build -j 1
```
