import TFGLean.Basic
import Mathlib
import TFGLean.Hamiltonia_i_Algebra
import TFGLean.Estat_Fonamental
import TFGLean.Estats_Excitats

/-
Salvador A. Rivas Sastre

Papà i mamà

Nostre Senyor ens Ampare
-/

namespace Espectre_Transmon
open Espectre_Transmon

-- Espai vectorial complex de quatre components.
abbrev Estat4 := Fin 4 → ℂ

-- Identitat de l'espai d'estats.
def identitat4 : Module.End ℂ Estat4 :=
  1

-- Element diagonal del Hamiltonià per a l'estat n+k.
def energiaDiagonal (Ec ng : ℝ) (n : ℤ) (k : Fin 4) : ℝ :=
  4 * Ec * ((n + (k : ℤ) : ℝ) - ng)^2

-- DEFINICIÓ DEL HAMILTONIÀ TRUNCAT
noncomputable def Hamiltonia4 (Ec Ej ng : ℝ) (n : ℤ) :
    Module.End ℂ Estat4 := by
  let f : Estat4 →ₗ[ℂ] Estat4 :=
    { toFun := fun ψ k =>
  (energiaDiagonal Ec ng n k : ℂ) * ψ k
  - (Ej / 2 : ℝ) *
    ((if h : k.val = 0 then 0
      else ψ ⟨k.val - 1, by omega⟩) +
     (if h : k.val = 3 then 0
      else ψ ⟨k.val + 1, by omega⟩))
      map_add' := by
        intro ψ φ
        ext k
        simp only [Pi.add_apply]
        by_cases h₀ : k.val = 0 <;>
        by_cases h₃ : k.val = 3 <;>
        simp [h₀, h₃] <;>
        ring
      map_smul' := by
        intro c ψ
        ext k
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases h₀ : k.val = 0 <;>
        by_cases h₃ : k.val = 3 <;>
        simp [h₀, h₃]
        <;> ring}
  exact f

theorem Hamiltonia4_apply_zero (Ec Ej ng : ℝ) (n : ℤ) (ψ : Estat4) :
    (Hamiltonia4 Ec Ej ng n ψ) 0 =
      ((energiaDiagonal Ec ng n 0 : ℝ) : ℂ) * ψ 0 - ((Ej / 2 : ℝ) : ℂ) * ψ 1 := by
  simp [Hamiltonia4, energiaDiagonal]

theorem Hamiltonia4_apply_one (Ec Ej ng : ℝ) (n : ℤ) (ψ : Estat4) :
    (Hamiltonia4 Ec Ej ng n ψ) 1 =
      ((energiaDiagonal Ec ng n 1 : ℝ) : ℂ) * ψ 1 - ((Ej / 2 : ℝ) : ℂ) * (ψ 0 + ψ 2) := by
  simp [Hamiltonia4, energiaDiagonal]

theorem Hamiltonia4_apply_two (Ec Ej ng : ℝ) (n : ℤ) (ψ : Estat4) :
    (Hamiltonia4 Ec Ej ng n ψ) 2 =
      ((energiaDiagonal Ec ng n 2 : ℝ) : ℂ) * ψ 2 - ((Ej / 2 : ℝ) : ℂ) * (ψ 1 + ψ 3) := by
  simp [Hamiltonia4, energiaDiagonal]

theorem Hamiltonia4_apply_three (Ec Ej ng : ℝ) (n : ℤ) (ψ : Estat4) :
    (Hamiltonia4 Ec Ej ng n ψ) 3 =
      ((energiaDiagonal Ec ng n 3 : ℝ) : ℂ) * ψ 3 - ((Ej / 2 : ℝ) : ℂ) * ψ 2 := by
  simp [Hamiltonia4, energiaDiagonal]

-- Representació matricial del Hamiltonià truncat.
noncomputable def Hamiltonia4Matrix (Ec Ej ng : ℝ) (n : ℤ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if i = j then
      (energiaDiagonal Ec ng n i : ℂ)
    else if i.val + 1 = j.val ∨
            j.val + 1 = i.val then
      (-(Ej / 2 : ℝ) : ℂ)
    else
      0

-- Teoremes sobre matriu hamiltoniana: elements diagonal
theorem Hamiltonia4Matrix_diagonal (Ec Ej ng : ℝ) (n : ℤ) (i : Fin 4) :
    Hamiltonia4Matrix Ec Ej ng n i i = (energiaDiagonal Ec ng n i : ℂ) := by
  simp [Hamiltonia4Matrix]

-- Teoremes sobre matriu hamiltoniana: elements fora diagonal
theorem Hamiltonia4Matrix_01 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 0 1 = (-(Ej / 2 : ℝ) : ℂ) := by
  simp [Hamiltonia4Matrix]

theorem Hamiltonia4Matrix_12 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 1 2 = (-(Ej / 2 : ℝ) : ℂ) := by
  simp [Hamiltonia4Matrix]

theorem Hamiltonia4Matrix_23 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 2 3 = (-(Ej / 2 : ℝ) : ℂ) := by
  simp [Hamiltonia4Matrix]

-- teoremes sobre matriu hamiltonia: elements nuls
theorem Hamiltonia4Matrix_02 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 0 2 = 0 := by
  simp [Hamiltonia4Matrix]

theorem Hamiltonia4Matrix_03 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 0 3 = 0 := by
  simp [Hamiltonia4Matrix]

theorem Hamiltonia4Matrix_13 (Ec Ej ng : ℝ) (n : ℤ) :
    Hamiltonia4Matrix Ec Ej ng n 1 3 = 0 := by
  simp [Hamiltonia4Matrix]

-- Demostració matriu conjugada
theorem Hamiltonia4Matrix_conj (Ec Ej ng : ℝ) (n : ℤ) (i j : Fin 4) :
    star (Hamiltonia4Matrix Ec Ej ng n i j) = Hamiltonia4Matrix Ec Ej ng n i j := by
  simp [Hamiltonia4Matrix, energiaDiagonal]

-- Demostració simetria
theorem Hamiltonia4Matrix_symm (Ec Ej ng : ℝ) (n : ℤ) (i j : Fin 4) :
    Hamiltonia4Matrix Ec Ej ng n i j = Hamiltonia4Matrix Ec Ej ng n j i := by
  simp only [Hamiltonia4Matrix]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h, or_comm]

-- Demostració hermitica
theorem Hamiltonia4Matrix_hermitian (Ec Ej ng : ℝ) (n : ℤ) (i j : Fin 4) :
    star (Hamiltonia4Matrix Ec Ej ng n j i) = Hamiltonia4Matrix Ec Ej ng n i j := by
  rw [Hamiltonia4Matrix_conj]
  exact Hamiltonia4Matrix_symm Ec Ej ng n j i

-- DEfinim existencia autovalor => z := autovalor
def EsAutovalor (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) : Prop :=
  ∃ ψ : Estat4,
    ψ ≠ 0 ∧
    Hamiltonia4 Ec Ej ng n ψ =
      z • ψ

-- Ara definim els autovalors reals
def AutovalorReal (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) :
    Prop :=
  EsAutovalor Ec Ej ng n z →
    z.im = 0

-- Producte hermític canònic de l'espai de quatre estats: producte intern
def producteIntern4
    (ψ φ : Estat4) : ℂ :=
  ∑ k : Fin 4, star (ψ k) * φ k

-- Simetria hermítica
theorem producteIntern4_conj_symm (ψ φ : Estat4) :
    star (producteIntern4 ψ φ) = producteIntern4 φ ψ := by
  simp [producteIntern4, mul_comm]

-- Demosrtaciño ⟨ψ|ψ⟩ ∈ ℝ > 0
theorem producteIntern4_self_conj (ψ : Estat4) :
    star (producteIntern4 ψ ψ) = producteIntern4 ψ ψ := by
  exact producteIntern4_conj_symm ψ ψ

-- Demostrem que el hamiltonià és autoadjunt
lemma producteIntern4_eq_sum (ψ φ : Estat4) :
    producteIntern4 ψ φ = ∑ k : Fin 4, star (ψ k) * φ k := by
  rfl

theorem Hamiltonia4_eq_matrix (Ec Ej ng : ℝ) (n : ℤ) (ψ : Estat4) :
    Hamiltonia4 Ec Ej ng n ψ =
      fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j := by
  ext i
  fin_cases i <;>
    simp [Hamiltonia4, Hamiltonia4Matrix,
      energiaDiagonal, Fin.sum_univ_succ] <;>
    ring

theorem Hamiltonia4Matrix_real (Ec Ej ng : ℝ) (n : ℤ) (i j : Fin 4) :
    star (Hamiltonia4Matrix Ec Ej ng n i j) = Hamiltonia4Matrix Ec Ej ng n i j := by
  simp [Hamiltonia4Matrix]

theorem Hamiltonia4Matrix_star
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i j : Fin 4) :
    star ((Hamiltonia4Matrix Ec Ej ng n) i j) =
      (Hamiltonia4Matrix Ec Ej ng n) j i := by
  rw [Hamiltonia4Matrix_real]
  exact Hamiltonia4Matrix_symm Ec Ej ng n i j

theorem Hamiltonia4Matrix_selfAdjoint (Ec Ej ng : ℝ) (n : ℤ) (ψ φ : Estat4) :
    (∑ i : Fin 4,
      star (ψ i) *
        ∑ j : Fin 4,
          (Hamiltonia4Matrix Ec Ej ng n) i j * φ j) =
    (∑ i : Fin 4,
      star (∑ j : Fin 4,
        (Hamiltonia4Matrix Ec Ej ng n) i j * ψ j) * φ i) := by
  let M := Hamiltonia4Matrix Ec Ej ng n
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        star (ψ i) * (M i j * φ j) := by
          dsimp [M]
          simp_rw [Finset.mul_sum]
    _ = ∑ j : Fin 4, ∑ i : Fin 4,
        star (ψ i) * (M i j * φ j) := by
          exact Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        star (ψ j) * (M j i * φ i) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        star (M i j * ψ j) * φ i := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [star_mul]
          rw [Hamiltonia4Matrix_star]
          ring
    _ = ∑ i : Fin 4,
        star (∑ j : Fin 4, M i j * ψ j) * φ i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_mul]
          congr 1
          symm
          exact map_sum (starRingEnd ℂ)
            (fun j : Fin 4 => M i j * ψ j) Finset.univ

theorem Hamiltonia4_selfAdjoint (Ec Ej ng : ℝ) (n : ℤ) (ψ φ : Estat4) :
    producteIntern4 ψ
      (Hamiltonia4 Ec Ej ng n φ) =
    producteIntern4
      (Hamiltonia4 Ec Ej ng n ψ) φ := by
  unfold producteIntern4
  simp_rw [Hamiltonia4_eq_matrix]
  exact Hamiltonia4Matrix_selfAdjoint Ec Ej ng n ψ φ

-- Demostració que producte intern de vector no nul és positiu
theorem producteIntern4_self_pos (ψ : Estat4) (hψ : ψ ≠ 0) :
    0 < (producteIntern4 ψ ψ).re := by
  unfold producteIntern4
  have hnonneg :
      ∀ k : Fin 4, 0 ≤ ‖ψ k‖ ^ 2 := by
    intro k
    positivity
  have hexists : ∃ k : Fin 4, ψ k ≠ 0 := by
    by_contra h
    push Not at h
    apply hψ
    funext k
    exact h k
  obtain ⟨k₀, hk₀⟩ := hexists
  have hpos : 0 < ‖ψ k₀‖ ^ 2 := by
    apply pow_pos
    exact norm_pos_iff.mpr hk₀
  have hsum :
      0 < ∑ k : Fin 4, ‖ψ k‖ ^ 2 := by
    apply Finset.sum_pos'
    · intro k hk
      positivity
    · exact ⟨k₀, Finset.mem_univ k₀, hpos⟩
  have hsum_eq :
      (∑ k : Fin 4, star (ψ k) * ψ k).re =
        ∑ k : Fin 4, ‖ψ k‖ ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Complex.mul_re, Complex.star_def,
      Complex.norm_def]
    rw [Real.sq_sqrt]
    · simp [Complex.normSq]
    · exact Complex.normSq_nonneg (ψ k)
  rw [hsum_eq]
  exact hsum

-- Demostració de que autovalors són reals
theorem autovalor_real (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) (hz : EsAutovalor Ec Ej ng n z) :
    z.im = 0 := by
  rcases hz with ⟨ψ, hψ, heigen⟩
  have hself :=
    Hamiltonia4_selfAdjoint Ec Ej ng n ψ ψ
  have hnorm :=
    producteIntern4_self_pos ψ hψ
  have hleft :
      producteIntern4 ψ
        (Hamiltonia4 Ec Ej ng n ψ) =
      z * producteIntern4 ψ ψ := by
    rw [heigen]
    unfold producteIntern4
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hright :
      producteIntern4
        (Hamiltonia4 Ec Ej ng n ψ) ψ =
      star z * producteIntern4 ψ ψ := by
    rw [heigen]
    unfold producteIntern4
    simp only [Pi.smul_apply, smul_eq_mul, star_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hleft, hright] at hself
  have hzreal :
      z * producteIntern4 ψ ψ =
        star z * producteIntern4 ψ ψ := hself
  have hnorm_ne :
      producteIntern4 ψ ψ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hconj : z = star z := by
    exact (mul_right_cancel₀ hnorm_ne hzreal)
  have him : z.im = -(z.im) := by
    have := congrArg Complex.im hconj
    simpa using this
  linarith

-- Definim la matriu característica
noncomputable def matriuCaracteristica (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Hamiltonia4Matrix Ec Ej ng n -
    z • (1 : Matrix (Fin 4) (Fin 4) ℂ)

-- Definim el determinant característic
noncomputable def polinomiCaracteristic (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  Matrix.det (matriuCaracteristica Ec Ej ng n z)

-- Definim el polinomi característic
def ArrelCaracteristica (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) :
    Prop :=
  polinomiCaracteristic Ec Ej ng n z = 0

-- Ara relacionem els autovalors amb el determinant
theorem autovalor_implica_arrelCaracteristica (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ)
    (hz : EsAutovalor Ec Ej ng n z) :
    ArrelCaracteristica Ec Ej ng n z := by
  rcases hz with ⟨ψ, hψ, heigen⟩
  unfold ArrelCaracteristica polinomiCaracteristic
  let A := matriuCaracteristica Ec Ej ng n z
  have hmatrix : A.mulVec ψ = 0 := by
    ext i
    simp [A, matriuCaracteristica,
      Matrix.sub_mulVec, Matrix.smul_mulVec]
    have he := congrFun heigen i
    simp only [Hamiltonia4_eq_matrix] at he
    exact sub_eq_zero.mpr he
  have hnotinj : ¬ Function.Injective A.mulVec := by
    intro hinj
    have hzero : ψ = 0 := by
      apply hinj
      simpa using hmatrix
    exact hψ hzero
  have hdet : Matrix.det A = 0 := by
    by_contra h
    have hunit : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr h
    exact hnotinj (Matrix.mulVec_injective_of_isUnit hunit)
  exact hdet

-- Definim diagonals i terme d'acoblament
noncomputable def diagonalComplex (Ec ng : ℝ) (n : ℤ) (k : Fin 4) : ℂ :=
  (energiaDiagonal Ec ng n k : ℂ)

noncomputable def acoblament (Ej : ℝ) : ℂ :=
  (-(Ej / 2 : ℝ) : ℂ)

-- DEfinim els determinants dels blocs principals
noncomputable def determinantRecursiu
    (d0 d1 d2 d3 t z : ℂ) : Fin 5 → ℂ
  | 0 => 1
  | 1 => d0 - z
  | 2 => (d1 - z) * determinantRecursiu d0 d1 d2 d3 t z 1
           - t^2
  | 3 => (d2 - z) * determinantRecursiu d0 d1 d2 d3 t z 2
           - t^2 * determinantRecursiu d0 d1 d2 d3 t z 1
  | 4 => (d3 - z) * determinantRecursiu d0 d1 d2 d3 t z 3
           - t^2 * determinantRecursiu d0 d1 d2 d3 t z 2

-- Demostrem la recurrencia
noncomputable def D0
    (_d0 _d1 _d2 _d3 _t _z : ℂ) : ℂ := 1

noncomputable def D1
    (d0 _d1 _d2 _d3 _t z : ℂ) : ℂ := d0 - z

noncomputable def D2
    (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  (d1 - z) * D1 d0 d1 d2 d3 t z
    - t^2 * D0 d0 d1 d2 d3 t z

noncomputable def D3
    (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  (d2 - z) * D2 d0 d1 d2 d3 t z
    - t^2 * D1 d0 d1 d2 d3 t z

noncomputable def D4
    (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  (d3 - z) * D3 d0 d1 d2 d3 t z
    - t^2 * D2 d0 d1 d2 d3 t z

theorem determinantRecursiu_eq_D0
    (d0 d1 d2 d3 t z : ℂ) :
    determinantRecursiu d0 d1 d2 d3 t z 0 =
      D0 d0 d1 d2 d3 t z := by
    simp [determinantRecursiu, D0]

theorem determinantRecursiu_eq_D1
    (d0 d1 d2 d3 t z : ℂ) :
    determinantRecursiu d0 d1 d2 d3 t z 1 =
      D1 d0 d1 d2 d3 t z := by
    simp [determinantRecursiu, D1]

theorem determinantRecursiu_eq_D2
    (d0 d1 d2 d3 t z : ℂ) :
    determinantRecursiu d0 d1 d2 d3 t z 2 =
      D2 d0 d1 d2 d3 t z := by
  simp [determinantRecursiu, D2, D1, D0]

theorem determinantRecursiu_eq_D3
    (d0 d1 d2 d3 t z : ℂ) :
    determinantRecursiu d0 d1 d2 d3 t z 3 =
      D3 d0 d1 d2 d3 t z := by
  simp [determinantRecursiu, D3, D2, D1, D0]

theorem determinantRecursiu_eq_D4
    (d0 d1 d2 d3 t z : ℂ) :
    determinantRecursiu d0 d1 d2 d3 t z 4 =
      D4 d0 d1 d2 d3 t z := by
  simp [determinantRecursiu, D4, D3, D2, D1, D0]

-- Demostrem la forma explícita de D4
theorem D4_formula (d0 d1 d2 d3 t z : ℂ) :
    D4 d0 d1 d2 d3 t z =
      (d3 - z) *
        ((d2 - z) *
          ((d1 - z) * (d0 - z) - t^2)
          - t^2 * (d0 - z))
      - t^2 *
        ((d1 - z) * (d0 - z) - t^2) := by
  simp [D4, D3, D2, D1, D0]

-- Definim els polinomis dels menors principals
noncomputable def P0
    (_d0 _d1 _d2 _d3 _t : ℂ) : Polynomial ℂ := 1

noncomputable def P1
    (d0 _d1 _d2 _d3 _t : ℂ) : Polynomial ℂ := Polynomial.C d0 - Polynomial.X

noncomputable def P2
    (d0 d1 d2 d3 t : ℂ) : Polynomial ℂ :=
  (Polynomial.C d1 - Polynomial.X) *
      P1 d0 d1 d2 d3 t
    - Polynomial.C (t^2) * P0 d0 d1 d2 d3 t

noncomputable def P3
    (d0 d1 d2 d3 t : ℂ) : Polynomial ℂ :=
  (Polynomial.C d2 - Polynomial.X) *
      P2 d0 d1 d2 d3 t
    - Polynomial.C (t^2) * P1 d0 d1 d2 d3 t

noncomputable def P4
    (d0 d1 d2 d3 t : ℂ) : Polynomial ℂ :=
  (Polynomial.C d3 - Polynomial.X) *
      P3 d0 d1 d2 d3 t
    - Polynomial.C (t^2) * P2 d0 d1 d2 d3 t

-- Relacionem els polinomis amb els determinants
theorem P0_eval (d0 d1 d2 d3 t z : ℂ) :
    (P0 d0 d1 d2 d3 t).eval z =
      D0 d0 d1 d2 d3 t z := by
  simp [P0, D0]

theorem P1_eval (d0 d1 d2 d3 t z : ℂ) :
    (P1 d0 d1 d2 d3 t).eval z =
      D1 d0 d1 d2 d3 t z := by
  simp [P1, D1]

theorem P2_eval (d0 d1 d2 d3 t z : ℂ) :
    (P2 d0 d1 d2 d3 t).eval z =
      D2 d0 d1 d2 d3 t z := by
  simp [P2, P1, P0, D2, D1, D0]

theorem P3_eval (d0 d1 d2 d3 t z : ℂ) :
    (P3 d0 d1 d2 d3 t).eval z =
      D3 d0 d1 d2 d3 t z := by
  simp [P3, P2, P1, P0, D3, D2, D1, D0]

theorem P4_eval (d0 d1 d2 d3 t z : ℂ) :
    (P4 d0 d1 d2 d3 t).eval z =
      D4 d0 d1 d2 d3 t z := by
  simp [P4, P3, P2, P1, P0, D4, D3, D2, D1, D0]

-- Demostrem que el polinomi és mònic
theorem P1_natDegree_le_one (d0 d1 d2 d3 t : ℂ) :
    (P1 d0 d1 d2 d3 t).natDegree ≤ 1 := by
  rw [P1]
  calc
    (Polynomial.C d0 - Polynomial.X).natDegree
        ≤ max (Polynomial.C d0).natDegree
            Polynomial.X.natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 1 := by
      simp

theorem P2_natDegree_le_two (d0 d1 d2 d3 t : ℂ) :
    (P2 d0 d1 d2 d3 t).natDegree ≤ 2 := by
  unfold P2
  calc
    _ ≤ max
        ((Polynomial.C d1 - Polynomial.X) *
          P1 d0 d1 d2 d3 t).natDegree
        (Polynomial.C (t ^ 2) *
          P0 d0 d1 d2 d3 t).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 := by
      apply max_le
      · calc
          _ ≤ (Polynomial.C d1 - Polynomial.X).natDegree +
              (P1 d0 d1 d2 d3 t).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 2 := by
            have h := P1_natDegree_le_one d0 d1 d2 d3 t
            have hC :
                (Polynomial.C d1 - Polynomial.X).natDegree ≤ 1 := by
              calc
                _ ≤ max (Polynomial.C d1).natDegree
                    Polynomial.X.natDegree :=
                  Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by
                  simp
            omega
      · simp [P0]

theorem P3_natDegree_le_three (d0 d1 d2 d3 t : ℂ) :
    (P3 d0 d1 d2 d3 t).natDegree ≤ 3 := by
  unfold P3
  calc
    _ ≤ max
        ((Polynomial.C d2 - Polynomial.X) *
          P2 d0 d1 d2 d3 t).natDegree
        (Polynomial.C (t ^ 2) *
          P1 d0 d1 d2 d3 t).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 3 := by
      apply max_le
      · calc
          _ ≤ (Polynomial.C d2 - Polynomial.X).natDegree +
              (P2 d0 d1 d2 d3 t).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 3 := by
            have h := P2_natDegree_le_two d0 d1 d2 d3 t
            have hC :
                (Polynomial.C d2 - Polynomial.X).natDegree ≤ 1 := by
              calc
                _ ≤ max (Polynomial.C d2).natDegree
                    Polynomial.X.natDegree :=
                  Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by simp
            omega
      · calc
          _ ≤ (Polynomial.C (t ^ 2)).natDegree +
              (P1 d0 d1 d2 d3 t).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 3 := by
            have h := P1_natDegree_le_one d0 d1 d2 d3 t
            simp
            omega

theorem P4_natDegree_le_four (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).natDegree ≤ 4 := by
  unfold P4
  calc
    _ ≤ max
        ((Polynomial.C d3 - Polynomial.X) *
          P3 d0 d1 d2 d3 t).natDegree
        (Polynomial.C (t ^ 2) *
          P2 d0 d1 d2 d3 t).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 4 := by
      apply max_le
      · calc
          _ ≤ (Polynomial.C d3 - Polynomial.X).natDegree +
              (P3 d0 d1 d2 d3 t).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 4 := by
            have h := P3_natDegree_le_three d0 d1 d2 d3 t
            have hC :
                (Polynomial.C d3 - Polynomial.X).natDegree ≤ 1 := by
              calc
                _ ≤ max (Polynomial.C d3).natDegree
                    Polynomial.X.natDegree :=
                  Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by simp
            omega
      · calc
          _ ≤ (Polynomial.C (t ^ 2)).natDegree +
              (P2 d0 d1 d2 d3 t).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 4 := by
            have h := P2_natDegree_le_two d0 d1 d2 d3 t
            simp
            omega

theorem D4_expand (d0 d1 d2 d3 t z : ℂ) :
    D4 d0 d1 d2 d3 t z =
      z^4 - (d0+d1+d2+d3)*z^3
        + (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2)*z^2
        + (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0+d1+d2+2*d3))*z
        + (d0*d1*d2*d3 -
           t^2*(d0*d3+d0*d1+d2*d3) + t^4) := by
  simp [D4, D3, D2, D1, D0]
  ring

theorem C_mul_X_distrib (a b : ℂ) :
    Polynomial.C a * Polynomial.C b =
      Polynomial.C (a * b) := by
  simp

theorem C_pow_two (a : ℂ) :
    Polynomial.C a ^ 2 = Polynomial.C (a ^ 2) := by
  simp

theorem C_pow_four (a : ℂ) :
    Polynomial.C a ^ 4 = Polynomial.C (a ^ 4) := by
  simp

theorem mul_C_sub_X (a b : ℂ) :
    (Polynomial.C a - Polynomial.X) * (Polynomial.C b - Polynomial.X) =
      Polynomial.C (a * b) - Polynomial.C (a + b) * Polynomial.X +
        Polynomial.X ^ 2 := by
  rw [map_add]
  simp only [map_mul]
  ring

theorem P1_mul_P2 (d0 d1 : ℂ) :
    (Polynomial.C d1 - Polynomial.X) *
      (Polynomial.C d0 - Polynomial.X) =
    Polynomial.C (d0 * d1) -
      Polynomial.C (d0 + d1) * Polynomial.X +
      Polynomial.X ^ 2 := by
  rw [mul_C_sub_X]
  rw [mul_comm d1 d0, add_comm d1 d0]

theorem P2_eq_expanded (d0 d1 d2 d3 t : ℂ) :
    P2 d0 d1 d2 d3 t =
      Polynomial.X ^ 2 -
        Polynomial.C (d0 + d1) * Polynomial.X +
        Polynomial.C (d0 * d1 - t^2) := by
  unfold P2 P1 P0
  rw [mul_C_sub_X]
  simp only [map_add, map_mul, map_sub]
  ring

theorem P2_expansion (d0 d1 d2 d3 t : ℂ) :
    P2 d0 d1 d2 d3 t =
      Polynomial.X ^ 2 -
        Polynomial.C (d0 + d1) * Polynomial.X +
        Polynomial.C (d0 * d1 - t^2) := by
  unfold P2 P1 P0
  simp only [map_add, map_sub, map_mul]
  ring

theorem P3_expansion (d0 d1 d2 _d3 t : ℂ) :
    (Polynomial.C d2 - Polynomial.X) *
      (Polynomial.X ^ 2 -
        Polynomial.C (d0 + d1) * Polynomial.X +
        Polynomial.C (d0 * d1 - t ^ 2)) -
      Polynomial.C (t ^ 2) * (Polynomial.C d0 - Polynomial.X) =
    -Polynomial.X ^ 3 +
      Polynomial.C (d0 + d1 + d2) * Polynomial.X ^ 2 -
      Polynomial.C (d0 * d1 + d0 * d2 + d1 * d2 - 2 * t ^ 2) *
        Polynomial.X +
      Polynomial.C (d0 * d1 * d2 - t ^ 2 * (d0 + d2)) := by
  have h : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := by
    change Polynomial.C (2 : ℂ) =
    Polynomial.C (2 : ℂ)
    rfl
  simp only [map_add, map_sub, map_mul]
  rw [h]
  ring

theorem P3_eq_expanded (d0 d1 d2 d3 t : ℂ) :
    P3 d0 d1 d2 d3 t =
      -Polynomial.X ^ 3 +
        Polynomial.C (d0 + d1 + d2) * Polynomial.X ^ 2 -
        Polynomial.C (d0*d1 + d0*d2 + d1*d2 - 2*t^2) *
          Polynomial.X +
        Polynomial.C (d0*d1*d2 - t^2*(d0+d2)) := by
  unfold P3
  rw [P2_expansion]
  exact P3_expansion d0 d1 d2 d3 t

lemma C_mul_X (a : ℂ) :
    Polynomial.C a * Polynomial.X =
      Polynomial.C a * Polynomial.X := by
  rfl

lemma C_mul_C (a b : ℂ) :
    Polynomial.C a * Polynomial.C b =
      Polynomial.C (a * b) := by
  simp

lemma C_add (a b : ℂ) :
    Polynomial.C (a + b) =
      Polynomial.C a + Polynomial.C b := by
  simp

lemma C_mul (a b : ℂ) :
    Polynomial.C (a * b) =
      Polynomial.C a * Polynomial.C b := by
  simp

lemma C_pow (a : ℂ) (n : ℕ) :
    Polynomial.C (a ^ n) = (Polynomial.C a) ^ n := by
  simp

lemma C_natCast (n : ℕ) :
    Polynomial.C (n : ℂ) = (n : Polynomial ℂ) := by
  simp

lemma C_mul_X' (a : ℂ) :
    Polynomial.C a * Polynomial.X = Polynomial.X * Polynomial.C a := by
  exact mul_comm _ _

theorem P4_expansion (d0 d1 d2 d3 t : ℂ) :
    P4 d0 d1 d2 d3 t =
      Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) * Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 + d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 + d0*d2*d3 + d1*d2*d3) +
            t^2 * (2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X +
        Polynomial.C
          (d0*d1*d2*d3 - t^2*(d0*d3 + d0*d1 + d2*d3) + t^4) := by
  unfold P4
  rw [P3_eq_expanded, P2_expansion]
  simp only [map_add, map_sub, map_mul, map_pow]
  have h2 : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := by
    change Polynomial.C (2 : ℂ) = Polynomial.C (2 : ℂ)
    rfl
  have h3 : Polynomial.C (3 : ℂ) = (3 : Polynomial ℂ) := by
    change Polynomial.C (3 : ℂ) = Polynomial.C (3 : ℂ)
    rfl
  simp only [map_add, map_mul, map_neg]
  rw [h2, h3]
  ring

theorem P4_eq_expanded (d0 d1 d2 d3 t : ℂ) :
    P4 d0 d1 d2 d3 t =
      Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X +
        Polynomial.C
          (d0*d1*d2*d3 -
           t^2*(d0*d3 + d0*d1 + d2*d3) +
           t^4) := by
  unfold P4
  rw [P3_eq_expanded, P2_expansion]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg]
  have h2 : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := by
    change Polynomial.C (2 : ℂ) = Polynomial.C (2 : ℂ)
    rfl
  have h3 : Polynomial.C (3 : ℂ) = (3 : Polynomial ℂ) := by
    change Polynomial.C (3 : ℂ) = Polynomial.C (3 : ℂ)
    rfl
  rw [h2, h3]
  ring

theorem P4_expanded (d0 d1 d2 d3 t : ℂ) :
    P4 d0 d1 d2 d3 t =
      Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X +
        Polynomial.C
          (d0*d1*d2*d3 -
           t^2*(d0*d3 + d0*d1 + d2*d3) +
           t^4) := by
  exact P4_eq_expanded d0 d1 d2 d3 t

theorem P4_monic
    (d0 d1 d2 d3 t : ℂ) :
    P4 d0 d1 d2 d3 t =
      Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X +
        Polynomial.C
          (d0*d1*d2*d3 -
           t^2*(d0*d3 + d0*d1 + d2*d3) +
           t^4) := by
  exact P4_eq_expanded d0 d1 d2 d3 t

-- DEmostrem el polinomi carcaterístic
theorem matriuCaracteristica_entry
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (i j : Fin 4) :
    matriuCaracteristica Ec Ej ng n z i j =
      if i = j then diagonalComplex Ec ng n i - z
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val
        then acoblament Ej
        else 0 := by
  simp only [matriuCaracteristica, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [diagonalComplex, acoblament]
  simp only [Hamiltonia4Matrix]
  split_ifs <;> simp

theorem matriuCaracteristica_eq_tridiagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ) :
    matriuCaracteristica Ec Ej ng n z =
      !![diagonalComplex Ec ng n 0 - z, acoblament Ej, 0, 0;
         acoblament Ej, diagonalComplex Ec ng n 1 - z, acoblament Ej, 0;
         0, acoblament Ej, diagonalComplex Ec ng n 2 - z, acoblament Ej;
         0, 0, acoblament Ej, diagonalComplex Ec ng n 3 - z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matriuCaracteristica_entry]

example (d0 d1 d2 d3 t z : ℂ) :
    (!![d0-z, t, 0, 0;
       t, d1-z, t, 0;
       0, t, d2-z, t;
       0, 0, t, d3-z] : Matrix (Fin 4) (Fin 4) ℂ) 0 0
      = d0 - z := by
  simp

theorem det_tridiagonal_2
    (a b t : ℂ) :
    (!![a, t; t, b] : Matrix (Fin 2) (Fin 2) ℂ).det =
      a * b - t^2 := by
  simp [Matrix.det_fin_two]
  <;> ring

theorem det_tridiagonal_3
    (a b c t : ℂ) :
    (!![a, t, 0;
       t, b, t;
       0, t, c] : Matrix (Fin 3) (Fin 3) ℂ).det =
      a * (b * c - t^2) - t^2 * c := by
  simp [Matrix.det_fin_three]
  <;> ring

theorem det_tridiagonal_4
    (a b c d t : ℂ) :
    (!![a, t, 0, 0;
       t, b, t, 0;
       0, t, c, t;
       0, 0, t, d] : Matrix (Fin 4) (Fin 4) ℂ).det =
      a * (b * (c * d - t^2) - t^2 * d)
        - t^2 * (c * d - t^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ]
  simp [Fin.succAbove]
  <;> ring

theorem matrix4_det_eq_D4
    (d0 d1 d2 d3 t z : ℂ) :
    (!![d0-z, t, 0, 0;
       t, d1-z, t, 0;
       0, t, d2-z, t;
       0, 0, t, d3-z] : Matrix (Fin 4) (Fin 4) ℂ).det =
      D4 d0 d1 d2 d3 t z := by
  rw [det_tridiagonal_4]
  simp [D4, D3, D2, D1, D0]
  <;> ring

theorem polinomiCaracteristic_eq_D4
    (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) :
    polinomiCaracteristic Ec Ej ng n z =
      D4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z := by
  unfold polinomiCaracteristic
  rw [matriuCaracteristica_eq_tridiagonal]
  exact matrix4_det_eq_D4
    (diagonalComplex Ec ng n 0)
    (diagonalComplex Ec ng n 1)
    (diagonalComplex Ec ng n 2)
    (diagonalComplex Ec ng n 3)
    (acoblament Ej) z


theorem polinomiCaracteristic_eq_P4_eval
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ) :
    polinomiCaracteristic Ec Ej ng n z =
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z := by
  rw [polinomiCaracteristic_eq_D4]
  rw [← P4_eval]

theorem autovalor_implica_arrelP4
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz : EsAutovalor Ec Ej ng n z) :
    (P4
      (diagonalComplex Ec ng n 0)
      (diagonalComplex Ec ng n 1)
      (diagonalComplex Ec ng n 2)
      (diagonalComplex Ec ng n 3)
      (acoblament Ej)).eval z = 0 := by
  have h :=
    autovalor_implica_arrelCaracteristica
      Ec Ej ng n z hz
  unfold ArrelCaracteristica at h
  rw [polinomiCaracteristic_eq_P4_eval] at h
  exact h

-- Demostració determinant zero implica nucli no trivial
theorem det_zero_implica_no_injective
    (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : Matrix.det A = 0) :
    ¬ Function.Injective A.mulVec := by
  intro hinj
  have hunit : IsUnit A :=
    (Matrix.mulVec_injective_iff_isUnit).mp hinj
  have hdetunit : IsUnit (Matrix.det A) :=
    (Matrix.isUnit_iff_isUnit_det A).mp hunit
  exact (isUnit_iff_ne_zero.mp hdetunit) hdet

-- Construïm vector no nul que pertany al nucli
theorem det_zero_implica_kernel_nontrivial
    (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : Matrix.det A = 0) :
    ∃ ψ : Estat4, ψ ≠ 0 ∧ A.mulVec ψ = 0 := by
  have hnotinj :=
    det_zero_implica_no_injective A hdet
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨x, y, hxy, hsame⟩
  refine ⟨x - y, ?_, ?_⟩
  · intro hzero
    apply hsame
    exact sub_eq_zero.mp hzero
  · rw [Matrix.mulVec_sub, hxy]
    simp

-- Demostrem implicació recíproca
theorem arrelP4_implica_autovalor (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ)
    (hz :
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0) :
    EsAutovalor Ec Ej ng n z := by
  unfold EsAutovalor
  have hdet :
      Matrix.det (matriuCaracteristica Ec Ej ng n z) = 0 := by
    change polinomiCaracteristic Ec Ej ng n z = 0
    rw [polinomiCaracteristic_eq_P4_eval]
    exact hz
  obtain ⟨ψ, hψ, hkernel⟩ :=
    det_zero_implica_kernel_nontrivial
      (matriuCaracteristica Ec Ej ng n z) hdet
  refine ⟨ψ, hψ, ?_⟩
  ext i
  have hi := congrFun hkernel i
  have hi' :
      (∑ j : Fin 4,
        matriuCaracteristica Ec Ej ng n z i j * ψ j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hi
  have hentry :
      matriuCaracteristica Ec Ej ng n z =
        Hamiltonia4Matrix Ec Ej ng n -
          z • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rfl
  have hkernel' :
      (Hamiltonia4Matrix Ec Ej ng n).mulVec ψ -
        z • ψ = 0 := by
    have := hkernel
    rw [hentry] at this
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at this
    exact this
  have heq :
      Hamiltonia4 Ec Ej ng n ψ =
        z • ψ := by
    rw [Hamiltonia4_eq_matrix]
    ext i
    have hi := congrFun hkernel' i
    change
      (∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j)
        - z * ψ i = 0 at hi
    exact sub_eq_zero.mp hi
  exact congrFun heq i

-- Teorema central
theorem autovalor_iff_arrelP4 (Ec Ej ng : ℝ) (n : ℤ) (z : ℂ) :
    EsAutovalor Ec Ej ng n z ↔
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0 := by
  constructor
  · exact autovalor_implica_arrelP4 Ec Ej ng n z
  · exact arrelP4_implica_autovalor Ec Ej ng n z

-- Definim matriu com a hermitica
theorem Hamiltonia4Matrix_isHermitian (Ec Ej ng : ℝ) (n : ℤ) :
    (Hamiltonia4Matrix Ec Ej ng n).IsHermitian := by
  exact Matrix.IsHermitian.ext fun i j =>
    Hamiltonia4Matrix_star Ec Ej ng n j i

-- Demostració de que existixen 4 autovalors
theorem P4_coeff_four (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).coeff 4 = 1 := by
  rw [P4_eq_expanded]
  have h3 :
      (Polynomial.C (-(d0 + d1 + d2 + d3)) *
        Polynomial.X ^ 3).natDegree < 4 := by
    calc
      _ ≤ (Polynomial.C (-(d0 + d1 + d2 + d3))).natDegree +
          (Polynomial.X ^ 3).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 3 := by
        rw [Polynomial.natDegree_C]
        simp
      _ < 4 := by norm_num
  have h2 :
      (Polynomial.C
        (d0*d1 + d0*d2 + d0*d3 +
         d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
        Polynomial.X ^ 2).natDegree < 4 := by
    calc
      _ ≤
          (Polynomial.C
            (d0*d1 + d0*d2 + d0*d3 +
             d1*d2 + d1*d3 + d2*d3 - 3*t^2)).natDegree +
          (Polynomial.X ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 2 := by
        rw [Polynomial.natDegree_C]
        simp
      _ < 4 := by norm_num
  have h1 :
      (Polynomial.C
        (-(d0*d1*d2 + d0*d1*d3 +
           d0*d2*d3 + d1*d2*d3) +
         t^2*(2*d0 + d1 + d2 + 2*d3)) *
        Polynomial.X).natDegree < 4 := by
    calc
      _ ≤
          (Polynomial.C
            (-(d0*d1*d2 + d0*d1*d3 +
               d0*d2*d3 + d1*d2*d3) +
             t^2*(2*d0 + d1 + d2 + 2*d3))).natDegree +
          Polynomial.X.natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 1 := by
        rw [Polynomial.natDegree_C]
        simp
      _ < 4 := by norm_num
  have h0 :
      (Polynomial.C
        (d0*d1*d2*d3 -
         t^2*(d0*d3 + d0*d1 + d2*d3) +
         t^4)).natDegree < 4 := by
    rw [Polynomial.natDegree_C]
    omega
  have hc3 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt h3
  have hc2 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt h2
  have hc1 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt h1
  have hc0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt h0
  simp only [Polynomial.coeff_add,
    Polynomial.coeff_X_pow]
  rw [hc3, hc2, hc1, hc0]
  norm_num

-- Demostració que coeficients superiors són zero
theorem P4_coeff_five (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).coeff 5 = 0 := by
  rw [P4_eq_expanded]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hX4 :
      (Polynomial.X ^ 4 : Polynomial ℂ).natDegree ≤ 4 := by
    simp
  have hX3 :
      (Polynomial.C (-(d0 + d1 + d2 + d3)) *
        Polynomial.X ^ 3 : Polynomial ℂ).natDegree ≤ 3 := by
    calc
      _ ≤ (Polynomial.C (-(d0 + d1 + d2 + d3))).natDegree +
          (Polynomial.X ^ 3).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 3 := by
        rw [Polynomial.natDegree_C]
        simp
  have hX2 :
      (Polynomial.C
        (d0*d1 + d0*d2 + d0*d3 +
         d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
        Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by
    calc
      _ ≤
          (Polynomial.C
            (d0*d1 + d0*d2 + d0*d3 +
             d1*d2 + d1*d3 + d2*d3 - 3*t^2)).natDegree +
          (Polynomial.X ^ 2).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 2 := by
        rw [Polynomial.natDegree_C]
        simp
  have hX1 :
      (Polynomial.C
        (-(d0*d1*d2 + d0*d1*d3 +
           d0*d2*d3 + d1*d2*d3) +
         t^2*(2*d0 + d1 + d2 + 2*d3)) *
        Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
    calc
      _ ≤
          (Polynomial.C
            (-(d0*d1*d2 + d0*d1*d3 +
               d0*d2*d3 + d1*d2*d3) +
             t^2*(2*d0 + d1 + d2 + 2*d3))).natDegree +
          Polynomial.X.natDegree :=
        Polynomial.natDegree_mul_le
      _ = 0 + 1 := by
        rw [Polynomial.natDegree_C]
        simp
  have hC :
      (Polynomial.C
        (d0*d1*d2*d3 -
         t^2*(d0*d3 + d0*d1 + d2*d3) +
         t^4) : Polynomial ℂ).natDegree ≤ 0 := by
    rw [Polynomial.natDegree_C]
  have hsum1 :
      (Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3).natDegree ≤ 4 := by
    exact le_trans
      (Polynomial.natDegree_add_le _ _)
      (by omega)
  have hsum2 :
      (Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2).natDegree ≤ 4 := by
    exact le_trans
      (Polynomial.natDegree_add_le _ _)
      (by omega)
  have hsum3 :
      (Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X).natDegree ≤ 4 := by
    exact le_trans
      (Polynomial.natDegree_add_le _ _)
      (by omega)
  have hsum4 :
      (Polynomial.X ^ 4 +
        Polynomial.C (-(d0 + d1 + d2 + d3)) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (d0*d1 + d0*d2 + d0*d3 +
           d1*d2 + d1*d3 + d2*d3 - 3*t^2) *
          Polynomial.X ^ 2 +
        Polynomial.C
          (-(d0*d1*d2 + d0*d1*d3 +
             d0*d2*d3 + d1*d2*d3) +
           t^2*(2*d0 + d1 + d2 + 2*d3)) *
          Polynomial.X +
        Polynomial.C
          (d0*d1*d2*d3 -
           t^2*(d0*d3 + d0*d1 + d2*d3) +
           t^4)).natDegree ≤ 4 := by
    exact le_trans
      (Polynomial.natDegree_add_le _ _)
      (by omega)
  omega

-- Generalitzem
theorem P4_coeff_above_four
    (d0 d1 d2 d3 t : ℂ)
    (k : ℕ)
    (hk : 4 < k) :
    (P4 d0 d1 d2 d3 t).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt
    (P4_natDegree_le_four d0 d1 d2 d3 t) hk

-- DEFINICIÓ FRACCIONS CONTINUES!!!
noncomputable def fraccioContinua4
    (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  (d3 - z) -
    t^2 /
      ((d2 - z) -
        t^2 /
          ((d1 - z) -
            t^2 / (d0 - z)))

-- Demostració relació D2/D1
theorem D2_div_D1
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    D2 d0 d1 d2 d3 t z /
      D1 d0 d1 d2 d3 t z =
    (d1 - z) - t^2 / (d0 - z) := by
  unfold D2 D1 D0 at *
  have h : d0 - z ≠ 0 := hD1
  field_simp [h]

-- Demostració relació D3/D2
theorem D3_div_D2
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    D3 d0 d1 d2 d3 t z /
      D2 d0 d1 d2 d3 t z =
    (d2 - z) -
      t^2 *
        D1 d0 d1 d2 d3 t z /
        D2 d0 d1 d2 d3 t z := by
  unfold D3
  field_simp

-- Demostració relació D3/D2
theorem D4_div_D3
    (d0 d1 d2 d3 t z : ℂ)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    D4 d0 d1 d2 d3 t z /
      D3 d0 d1 d2 d3 t z =
    (d3 - z) -
      t^2 *
        D2 d0 d1 d2 d3 t z /
        D3 d0 d1 d2 d3 t z := by
  unfold D4
  field_simp

-- Demostració identitat completa
theorem D4_div_D3_eq_fraccioContinua4
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    D4 d0 d1 d2 d3 t z /
      D3 d0 d1 d2 d3 t z =
    fraccioContinua4 d0 d1 d2 d3 t z := by
  rw [D4_div_D3 d0 d1 d2 d3 t z hD3]
  unfold fraccioContinua4
  have h23 :
      D2 d0 d1 d2 d3 t z / D3 d0 d1 d2 d3 t z =
      1 / (D3 d0 d1 d2 d3 t z /
        D2 d0 d1 d2 d3 t z) := by
    field_simp [hD2, hD3]
  have h12 :
      D1 d0 d1 d2 d3 t z / D2 d0 d1 d2 d3 t z =
      1 / (D2 d0 d1 d2 d3 t z /
        D1 d0 d1 d2 d3 t z) := by
    field_simp [hD1, hD2]
  calc
    d3 - z - t^2 * D2 d0 d1 d2 d3 t z /
        D3 d0 d1 d2 d3 t z
        =
        d3 - z - t^2 *
          (D2 d0 d1 d2 d3 t z /
            D3 d0 d1 d2 d3 t z) := by
          ring
    _ = d3 - z - t^2 /
          (D3 d0 d1 d2 d3 t z /
            D2 d0 d1 d2 d3 t z) := by
          rw [h23]
          ring
    _ = d3 - z -
          t^2 /
          ((d2 - z) -
            t^2 * (D1 d0 d1 d2 d3 t z /
              D2 d0 d1 d2 d3 t z)) := by
          rw [D3_div_D2 d0 d1 d2 d3 t z hD2]
          ring
    _ = d3 - z -
          t^2 /
          ((d2 - z) -
            t^2 / ((d1 - z) -
              t^2 / (d0 - z))) := by
          rw [h12]
          rw [D2_div_D1 d0 d1 d2 d3 t z hD1]
          ring

-- Relacionem les fraccions continues amb arrels
theorem D4_eq_zero_iff_fraccioContinua4_eq_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    D4 d0 d1 d2 d3 t z = 0 ↔
      fraccioContinua4 d0 d1 d2 d3 t z = 0 := by
  rw [← D4_div_D3_eq_fraccioContinua4
    d0 d1 d2 d3 t z hD1 hD2 hD3]
  constructor
  · intro h
    simp [h]
  · intro h
    have hdiv :
        D4 d0 d1 d2 d3 t z /
          D3 d0 d1 d2 d3 t z = 0 := h
    rcases (div_eq_zero_iff).mp hdiv with hnum | hden
    · exact hnum
    · exact (hD3 hden).elim

-- Connexió amb polinomi característic
theorem P4_eval_eq_zero_iff_fraccioContinua4_eq_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    (P4 d0 d1 d2 d3 t).eval z = 0 ↔
      fraccioContinua4 d0 d1 d2 d3 t z = 0 := by
  rw [P4_eval]
  exact D4_eq_zero_iff_fraccioContinua4_eq_zero
    d0 d1 d2 d3 t z hD1 hD2 hD3

-- Definim els pivots d'eliminació
noncomputable def pivot0 (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  D1 d0 d1 d2 d3 t z

noncomputable def pivot1 (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  D2 d0 d1 d2 d3 t z /
    D1 d0 d1 d2 d3 t z

noncomputable def pivot2 (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  D3 d0 d1 d2 d3 t z /
    D2 d0 d1 d2 d3 t z

noncomputable def pivot3 (d0 d1 d2 d3 t z : ℂ) : ℂ :=
  D4 d0 d1 d2 d3 t z /
    D3 d0 d1 d2 d3 t z

-- Demostrem que els pivots són termes de fracció continua
theorem pivot0_eq
    (d0 d1 d2 d3 t z : ℂ) :
    pivot0 d0 d1 d2 d3 t z = d0 - z := by
  simp [pivot0, D1]

theorem pivot1_eq
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    pivot1 d0 d1 d2 d3 t z =
      (d1-z)-t^2/(d0-z) := by
  exact D2_div_D1 d0 d1 d2 d3 t z hD1

theorem pivot2_eq
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    pivot2 d0 d1 d2 d3 t z =
      (d2-z)-
        t^2 * D1 d0 d1 d2 d3 t z /
          D2 d0 d1 d2 d3 t z := by
  exact D3_div_D2 d0 d1 d2 d3 t z hD2

theorem pivot3_eq
    (d0 d1 d2 d3 t z : ℂ)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot3 d0 d1 d2 d3 t z =
      (d3-z)-
        t^2 * D2 d0 d1 d2 d3 t z /
          D3 d0 d1 d2 d3 t z := by
  exact D4_div_D3 d0 d1 d2 d3 t z hD3

-- Demostrem que el producte dels pivots és el determinant
theorem pivot_product_eq_D4
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot0 d0 d1 d2 d3 t z *
      pivot1 d0 d1 d2 d3 t z *
      pivot2 d0 d1 d2 d3 t z *
      pivot3 d0 d1 d2 d3 t z =
    D4 d0 d1 d2 d3 t z := by
  unfold pivot0 pivot1 pivot2 pivot3
  field_simp [hD1, hD2, hD3]

-- Els autovalors són zeros dels pivots finals
theorem D4_eq_zero_iff_pivot3_eq_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    D4 d0 d1 d2 d3 t z = 0 ↔
      pivot3 d0 d1 d2 d3 t z = 0 := by
  unfold pivot3
  constructor
  · intro h
    simp [h]
  · intro h
    exact (div_eq_zero_iff).mp h |>.resolve_right hD3

-- Definició matriu tridiagonal
def diagonal4
    (d0 d1 d2 d3 : ℂ)
    (i : Fin 4) : ℂ :=
  if i.val = 0 then d0
  else if i.val = 1 then d1
  else if i.val = 2 then d2
  else d3

-- Matriu característica
noncomputable def matriuA4
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if i = j then
      diagonal4 d0 d1 d2 d3 i - z
    else if i.val + 1 = j.val ∨
            j.val + 1 = i.val then
      t
    else
      0

-- DEFIUNICIÓ I CONSTRUCCIÓ MATRIUS L I U
noncomputable def matriuL4
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if i = j then
      1
    else if i.val = 1 ∧ j.val = 0 then
      t / pivot0 d0 d1 d2 d3 t z
    else if i.val = 2 ∧ j.val = 1 then
      t / pivot1 d0 d1 d2 d3 t z
    else if i.val = 3 ∧ j.val = 2 then
      t / pivot2 d0 d1 d2 d3 t z
    else
      0

noncomputable def matriuU4
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    if i = j then
      if i.val = 0 then
        pivot0 d0 d1 d2 d3 t z
      else if i.val = 1 then
        pivot1 d0 d1 d2 d3 t z
      else if i.val = 2 then
        pivot2 d0 d1 d2 d3 t z
      else
        pivot3 d0 d1 d2 d3 t z
    else if i.val + 1 = j.val then
      t
    else
      0

-- Condició eliminació vàlida
theorem pivot0_ne_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    pivot0 d0 d1 d2 d3 t z ≠ 0 := by
  rw [pivot0_eq]
  exact hD1

theorem pivot1_ne_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    pivot1 d0 d1 d2 d3 t z ≠ 0 := by
  unfold pivot1
  exact div_ne_zero hD2 hD1

theorem pivot2_ne_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot2 d0 d1 d2 d3 t z ≠ 0 := by
  unfold pivot2
  exact div_ne_zero hD3 hD2

-- Recurrencia del segon pivot
theorem pivot2_recurrencia
    (d0 d1 d2 d3 t z : ℂ)
    (_hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    pivot2 d0 d1 d2 d3 t z =
      (d2 - z) -
        t^2 / pivot1 d0 d1 d2 d3 t z := by
  rw [pivot2_eq d0 d1 d2 d3 t z hD2]
  unfold pivot1
  field_simp [_hD1, hD2]

-- Recurrencia del tercer pivot
theorem pivot3_recurrencia
    (d0 d1 d2 d3 t z : ℂ)
    (_hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot3 d0 d1 d2 d3 t z =
      (d3 - z) -
        t^2 / pivot2 d0 d1 d2 d3 t z := by
  rw [pivot3_eq d0 d1 d2 d3 t z hD3]
  unfold pivot2
  field_simp [_hD2, hD3]

-- Identitats diagonals
theorem pivot1_diagonal
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    t^2 / pivot0 d0 d1 d2 d3 t z +
      pivot1 d0 d1 d2 d3 t z =
    d1 - z := by
  rw [pivot1_eq d0 d1 d2 d3 t z hD1]
  rw [pivot0_eq]
  ring

theorem pivot2_diagonal
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    t^2 / pivot1 d0 d1 d2 d3 t z +
      pivot2 d0 d1 d2 d3 t z =
    d2 - z := by
  rw [pivot2_recurrencia d0 d1 d2 d3 t z hD1 hD2]
  ring

theorem pivot3_diagonal
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    t^2 / pivot2 d0 d1 d2 d3 t z +
      pivot3 d0 d1 d2 d3 t z =
    d3 - z := by
  rw [pivot3_recurrencia d0 d1 d2 d3 t z hD2 hD3]
  ring

-- Factorització LU
lemma pivot0_mul_inv
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    pivot0 d0 d1 d2 d3 t z *
      (pivot0 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀ (pivot0_ne_zero d0 d1 d2 d3 t z hD1)

lemma pivot1_mul_inv
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    pivot1 d0 d1 d2 d3 t z *
      (pivot1 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀
    (pivot1_ne_zero d0 d1 d2 d3 t z hD1 hD2)

lemma pivot2_mul_inv
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot2 d0 d1 d2 d3 t z *
      (pivot2 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀
    (pivot2_ne_zero d0 d1 d2 d3 t z hD2 hD3)

lemma t_div_pivot0_mul
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    t =
      t / pivot0 d0 d1 d2 d3 t z *
        pivot0 d0 d1 d2 d3 t z := by
  have hp := pivot0_ne_zero d0 d1 d2 d3 t z hD1
  field_simp

lemma t_pivot0_identity
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    t =
      t * d0 * (d0 - z)⁻¹ -
        t * z * (d0 - z)⁻¹ := by
  have hz : d0 - z ≠ 0 := by
    simpa [D1] using hD1
  field_simp
  <;> ring

lemma pivot0_identity
    (d0 d1 d2 d3 t z : ℂ)
    (_hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    pivot0 d0 d1 d2 d3 t z = d0 - z := by
  exact pivot0_eq d0 d1 d2 d3 t z

lemma pivot0_mul_inv_eq_one
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    pivot0 d0 d1 d2 d3 t z *
      (pivot0 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀
    (pivot0_ne_zero d0 d1 d2 d3 t z hD1)

lemma pivot1_mul_inv_eq_one
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    pivot1 d0 d1 d2 d3 t z *
      (pivot1 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀
    (pivot1_ne_zero d0 d1 d2 d3 t z hD1 hD2)

lemma pivot2_mul_inv_eq_one
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    pivot2 d0 d1 d2 d3 t z *
      (pivot2 d0 d1 d2 d3 t z)⁻¹ = 1 := by
  exact mul_inv_cancel₀
    (pivot2_ne_zero d0 d1 d2 d3 t z hD2 hD3)

theorem D2_factor
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0) :
    D2 d0 d1 d2 d3 t z =
      (d1-z-t^2/(d0-z)) *
        D1 d0 d1 d2 d3 t z := by
  simp only [D2, D1, D0]
  have h : d0-z ≠ 0 := hD1
  field_simp

theorem pivot2_identity
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    d2-z =
      t / pivot1 d0 d1 d2 d3 t z * t +
      pivot2 d0 d1 d2 d3 t z := by
  rw [pivot2_eq d0 d1 d2 d3 t z hD2]
  rw [pivot1_eq d0 d1 d2 d3 t z hD1]
  rw [D2_factor d0 d1 d2 d3 t z hD1]
  field_simp
  <;> ring

theorem D3_factor
    (d0 d1 d2 d3 t z : ℂ)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0) :
    D3 d0 d1 d2 d3 t z =
      (d2-z-t^2 *
        D1 d0 d1 d2 d3 t z /
        D2 d0 d1 d2 d3 t z) *
        D2 d0 d1 d2 d3 t z := by
  simp only [D3]
  field_simp

theorem pivot3_identity
    (d0 d1 d2 d3 t z : ℂ)
    (_hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    d3-z =
      t / pivot2 d0 d1 d2 d3 t z * t +
      pivot3 d0 d1 d2 d3 t z := by
  rw [pivot3_eq d0 d1 d2 d3 t z hD3]
  rw [pivot2_eq d0 d1 d2 d3 t z hD2]
  rw [D3_factor d0 d1 d2 d3 t z hD2]
  field_simp
  <;> ring

theorem div_mul_cancel_complex
    (a b : ℂ) (hb : b ≠ 0) :
    a / b * b = a := by
  field_simp

theorem matriuA4_eq_L_mul_U
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    matriuA4 d0 d1 d2 d3 t z =
      matriuL4 d0 d1 d2 d3 t z *
      matriuU4 d0 d1 d2 d3 t z := by
  classical
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_succ,
matriuA4, matriuL4, matriuU4, diagonal4]
  case «0».«0» =>
    rw [pivot0_eq]
  case «1».«0» =>
    rw [pivot0_eq]
    have hz : d0 - z ≠ 0 := by
      simpa [D1] using hD1
    field_simp [hz]
  case «1».«1» =>
    rw [pivot0_eq, pivot1_eq d0 d1 d2 d3 t z hD1]
    have hz : d0 - z ≠ 0 := by
      simpa [D1] using hD1
    field_simp [hz]
    <;> ring
  case «2».«1» =>
    have hp := pivot1_ne_zero d0 d1 d2 d3 t z hD1 hD2
    field_simp [hp]
  case «2».«2» =>
    have hp0 := pivot0_ne_zero d0 d1 d2 d3 t z hD1
    have hp1 := pivot1_ne_zero d0 d1 d2 d3 t z hD1 hD2
    have hrel :
        D2 d0 d1 d2 d3 t z =
          pivot1 d0 d1 d2 d3 t z *
          D1 d0 d1 d2 d3 t z := by
      unfold pivot1
      field_simp
    rw [pivot2_eq d0 d1 d2 d3 t z hD2]
    field_simp [hp0, hp1, hD1, hD2]
    rw [hrel]
    <;> ring
  case «3».«2» =>
    have hp := pivot2_ne_zero d0 d1 d2 d3 t z hD2 hD3
    field_simp [hp]
  case «3».«3» =>
    have hp0 := pivot0_ne_zero d0 d1 d2 d3 t z hD1
    have hp1 := pivot1_ne_zero d0 d1 d2 d3 t z hD1 hD2
    have hp2 := pivot2_ne_zero d0 d1 d2 d3 t z hD2 hD3
    have hrel :
        D3 d0 d1 d2 d3 t z =
          pivot2 d0 d1 d2 d3 t z *
          D2 d0 d1 d2 d3 t z := by
      unfold pivot2
      field_simp
    rw [pivot3_eq d0 d1 d2 d3 t z hD3]
    field_simp [hp0, hp1, hp2, hD1, hD2, hD3]
    rw [hrel]
    <;> ring

-- Determinant matriu triangular inferior
theorem matriuL4_isLowerTriangular
    (d0 d1 d2 d3 t z : ℂ) :
    (matriuL4 d0 d1 d2 d3 t z).IsLowerTriangular := by
  intro i j hij
  have hji : i < j := hij
  simp only [matriuL4]
  split
  · exact False.elim (hji.ne (by assumption))
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

theorem matriuL4_det
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix.det (matriuL4 d0 d1 d2 d3 t z) = 1 := by
  rw [Matrix.det_of_isLowerTriangular
    (matriuL4 d0 d1 d2 d3 t z)
    (matriuL4_isLowerTriangular d0 d1 d2 d3 t z)]
  simp [matriuL4]

-- Determinant matriu triangular superior
theorem matriuU4_isUpperTriangular
    (d0 d1 d2 d3 t z : ℂ) :
    (matriuU4 d0 d1 d2 d3 t z).IsUpperTriangular := by
  intro i j hij
  simp only [matriuU4]
  by_cases heq : i = j
  · subst j
    simp at hij
  · simp only [ite_eq_right heq]
    by_cases hsucc : i.val + 1 = j.val
    · have hlt : j.val < i.val := hij
      omega
    · simp [hsucc]

theorem matriuU4_det
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix.det (matriuU4 d0 d1 d2 d3 t z) =
      pivot0 d0 d1 d2 d3 t z *
      pivot1 d0 d1 d2 d3 t z *
      pivot2 d0 d1 d2 d3 t z *
      pivot3 d0 d1 d2 d3 t z := by
  classical
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [matriuU4, Fin.prod_univ_succ]
    norm_num
    ring
  · exact matriuU4_isUpperTriangular d0 d1 d2 d3 t z

-- Determinant de la matriu original
theorem matriuA4_det_eq_pivot_product
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    Matrix.det (matriuA4 d0 d1 d2 d3 t z) =
      pivot0 d0 d1 d2 d3 t z *
      pivot1 d0 d1 d2 d3 t z *
      pivot2 d0 d1 d2 d3 t z *
      pivot3 d0 d1 d2 d3 t z := by
  rw [matriuA4_eq_L_mul_U d0 d1 d2 d3 t z
    hD1 hD2 hD3]
  rw [Matrix.det_mul]
  rw [matriuL4_det]
  rw [matriuU4_det]
  simp

theorem matriuA4_det_eq_D4
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    Matrix.det (matriuA4 d0 d1 d2 d3 t z) =
      D4 d0 d1 d2 d3 t z := by
  rw [matriuA4_det_eq_pivot_product
    d0 d1 d2 d3 t z hD1 hD2 hD3]
  exact pivot_product_eq_D4
    d0 d1 d2 d3 t z hD1 hD2 hD3

-- Connexió amb matriu A
theorem matriuA4_eq_matriuCaracteristica
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ) :
    matriuA4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z =
      matriuCaracteristica Ec Ej ng n z := by
  classical
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [matriuA4, matriuCaracteristica,
      diagonal4, diagonalComplex,
      acoblament, Hamiltonia4Matrix]

-- Definim els menors com a matrius
def matriuMenor2
    (d0 d1 t z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i = j then
      (if i.val = 0 then d0 - z else d1 - z)
    else
      t

def matriuMenor3
    (d0 d1 d2 t z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    if i = j then
      (if i.val = 0 then d0 - z
       else if i.val = 1 then d1 - z
       else d2 - z)
    else if i.val + 1 = j.val ∨
            j.val + 1 = i.val then
      t
    else
      0

-- Calcul determinant menors
theorem matriuMenor2_det
    (d0 d1 t z : ℂ) :
    Matrix.det (matriuMenor2 d0 d1 t z) =
      (d0-z)*(d1-z)-t^2 := by
  classical
  rw [Matrix.det_fin_two]
  simp [matriuMenor2]
  ring

-- Teorema general: determinant és igual a D4
theorem fin4_sum_product
    (f : Fin 4 → ℂ) :
    ∏ i : Fin 4, f i =
      f 0 * f 1 * f 2 * f 3 := by
  simp [Fin.prod_univ_succ]
  ring

theorem fin4_sum
    (f : Fin 4 → ℂ) :
    ∑ i : Fin 4, f i =
      f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  ring

theorem matriuA4_det_leibniz
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix.det (matriuA4 d0 d1 d2 d3 t z) =
      ∑ σ : Equiv.Perm (Fin 4),
        (↑↑(Equiv.Perm.sign σ) : ℂ) *
          ∏ i : Fin 4, matriuA4 d0 d1 d2 d3 t z (σ i) i := by
  classical
  exact Matrix.det_apply' _

theorem matriuA4_prod_row
    (d0 d1 d2 d3 t z : ℂ)
    (σ : Equiv.Perm (Fin 4)) :
    ∏ i : Fin 4,
      matriuA4 d0 d1 d2 d3 t z (σ i) i =
      matriuA4 d0 d1 d2 d3 t z (σ 0) 0 *
      matriuA4 d0 d1 d2 d3 t z (σ 1) 1 *
      matriuA4 d0 d1 d2 d3 t z (σ 2) 2 *
      matriuA4 d0 d1 d2 d3 t z (σ 3) 3 := by
  exact fin4_sum_product _

theorem matriuA4_prod_eq_zero_of_not_adjacent
    (d0 d1 d2 d3 t z : ℂ)
    (σ : Equiv.Perm (Fin 4))
    (i : Fin 4)
    (h : σ i ≠ i)
    (h₁ : (σ i).val + 1 ≠ i.val)
    (h₂ : i.val + 1 ≠ (σ i).val) :
    matriuA4 d0 d1 d2 d3 t z (σ i) i = 0 := by
  simp [matriuA4, h, h₁, h₂]

theorem test_fin_cases_perm :
    ∀ _σ : Equiv.Perm (Fin 4), True := by
  intro σ
  fin_cases σ <;> trivial

theorem matriuA4_identity_product
    (d0 d1 d2 d3 t z : ℂ) :
    ∏ i : Fin 4,
      matriuA4 d0 d1 d2 d3 t z i i =
      (d0-z) * (d1-z) * (d2-z) * (d3-z) := by
  rw [fin4_sum_product]
  simp [matriuA4, diagonal4]

lemma prod_fin_four_complex (f : Fin 4 → ℂ) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 := by
  simp only [Fin.prod_univ_succ]
  norm_num
  ring

theorem prod_fin4_complex (f : Fin 4 → ℂ) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  simp
  ring

theorem det_tridiagonal3
    (a0 a1 a2 t : ℂ) :
    Matrix.det
      (fun i j : Fin 3 =>
        if i = j then
          if i = 0 then a0
          else if i = 1 then a1
          else a2
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then t
        else 0) =
      a0 * a1 * a2 - t ^ 2 * a0 - t ^ 2 * a2 := by
  classical
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if i = j then
      if i = 0 then a0
      else if i = 1 then a1
      else a2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then t
    else 0
  change A.det = _
  rw [Matrix.det_fin_three]
  norm_num [A]
  ring

theorem det_tridiagonal2
    (a0 a1 t : ℂ) :
    Matrix.det
      (fun i j : Fin 2 =>
        if i = j then
          if i = 0 then a0 else a1
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then t
        else 0) =
      a0 * a1 - t ^ 2 := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
    if i = j then
      if i = 0 then a0 else a1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then t
    else 0
  change A.det = _
  rw [Matrix.det_fin_two]
  norm_num [A]
  ring

theorem det_tridiagonal4
    (a0 a1 a2 a3 t : ℂ) :
    Matrix.det (fun i j : Fin 4 =>
      if i = j then
        if i = 0 then a0
        else if i = 1 then a1
        else if i = 2 then a2
        else a3
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val
        then t
      else 0) =
    a0 * a1 * a2 * a3 -
      t ^ 2 * a2 * a3 -
      t ^ 2 * a0 * a3 -
      t ^ 2 * a0 * a1 +
      t ^ 4 := by
  classical
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    fun i j =>
      if i = j then
        if i = 0 then a0
        else if i = 1 then a1
        else if i = 2 then a2
        else a3
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val
        then t
      else 0
  change A.det = _
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  simp [A, Fin.succAbove, Fin.succ]
  have h1 :
      (A.submatrix Fin.succ Fin.succ).det =
        a1 * a2 * a3 - t ^ 2 * a1 - t ^ 2 * a3 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix, A, Fin.succ]
    ring
  have h2 :
      (A.submatrix Fin.succ (Fin.succAbove 1)).det =
        t * (a2 * a3 - t ^ 2) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix, A, Fin.succ, Fin.succAbove]
    ring
  rw [h1, h2]
  ring

theorem matriuA4_det_eq_D4_general
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix.det (matriuA4 d0 d1 d2 d3 t z) =
      D4 d0 d1 d2 d3 t z := by
  classical
  have hA :
      matriuA4 d0 d1 d2 d3 t z =
        (fun i j : Fin 4 =>
          if i = j then
            if i = 0 then d0 - z
            else if i = 1 then d1 - z
            else if i = 2 then d2 - z
            else d3 - z
          else if i.val + 1 = j.val ∨
                  j.val + 1 = i.val then t
          else 0) := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [matriuA4, diagonal4]
  rw [hA]
  rw [det_tridiagonal4]
  simp [D4, D3, D2, D1, D0]
  <;> ring

-- Recuperem la identitat
theorem determinant_eq_P4_eval_general
    (d0 d1 d2 d3 t z : ℂ) :
    Matrix.det (matriuA4 d0 d1 d2 d3 t z) =
      (P4 d0 d1 d2 d3 t).eval z := by
  rw [matriuA4_det_eq_D4_general]
  exact (P4_eval d0 d1 d2 d3 t z).symm

-- Caracterització arrels per determinant
theorem arrelP4_iff_determinant_zero
    (d0 d1 d2 d3 t z : ℂ) :
    (P4 d0 d1 d2 d3 t).eval z = 0 ↔
      Matrix.det (matriuA4 d0 d1 d2 d3 t z) = 0 := by
  rw [determinant_eq_P4_eval_general]

theorem matrix_det_ne_zero_of_mulVec_injective
    (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hinj : Function.Injective A.mulVec) :
    A.det ≠ 0 := by
  have hinjLin : Function.Injective A.mulVecLin := by
    intro x y hxy
    apply hinj
    simpa only [Matrix.mulVecLin_apply] using hxy
  have hbij : Function.Bijective A.mulVecLin := by
    constructor
    · exact hinjLin
    · exact (LinearMap.injective_iff_surjective).mp hinjLin
  let hEquiv : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.ofBijective A.mulVecLin hbij
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    LinearMap.toMatrix' (hEquiv.symm : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ))
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    ext v i
    simp [B]
    have hh : hEquiv (Pi.single v 1) = A.col v := by
      change (LinearEquiv.ofBijective A.mulVecLin hbij) (Pi.single v 1) = _
      rw [LinearEquiv.ofBijective_apply]
      ext j
      simp [ Matrix.mulVec_single]
    have hh' := congrArg hEquiv.symm hh
    rw [LinearEquiv.symm_apply_apply] at hh'
    exact (congrFun hh' i).symm
  have hprod : B.det * A.det = 1 := by
    calc
      B.det * A.det = (B * A).det := by
        rw [Matrix.det_mul]
      _ = 1 := by
        rw [hBA]
        simp
  intro hz
  rw [hz] at hprod
  simp at hprod

-- Polinomi característic té grau 4
theorem natDegree_of_monic_degree_four
    {p : Polynomial ℂ}
    (_h : p.Monic)
    (hd : p.degree = 4) :
    p.natDegree = 4 := by
  exact Polynomial.natDegree_eq_of_degree_eq_some hd

theorem P0_natDegree (d0 d1 d2 d3 t : ℂ) :
    (P0 d0 d1 d2 d3 t).natDegree = 0 := by
  simp [P0]

theorem P1_natDegree (d0 d1 d2 d3 t : ℂ) :
    (P1 d0 d1 d2 d3 t).natDegree = 1 := by
  unfold P1
  rw [Polynomial.natDegree_sub]
  rw [Polynomial.natDegree_X_sub_C]

theorem C_sub_X_natDegree (d : ℂ) :
    (Polynomial.C d - Polynomial.X).natDegree = 1 := by
  rw [Polynomial.natDegree_sub]
  rw [Polynomial.natDegree_X_sub_C]

theorem P2_natDegree (d0 d1 d2 d3 t : ℂ) :
    (P2 d0 d1 d2 d3 t).natDegree = 2 := by
  unfold P2
  simp only [P0]
  have h1 : (Polynomial.C d1 - Polynomial.X).natDegree = 1 :=
    C_sub_X_natDegree d1
  have h2 : (P1 d0 d1 d2 d3 t).natDegree = 1 :=
    P1_natDegree d0 d1 d2 d3 t
  have hn1 : Polynomial.C d1 - Polynomial.X ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h1] at hh
    norm_num at hh
  have hn2 : P1 d0 d1 d2 d3 t ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h2] at hh
    norm_num at hh
  have hm :
      ((Polynomial.C d1 - Polynomial.X) *
        P1 d0 d1 d2 d3 t).natDegree = 2 := by
    rw [Polynomial.natDegree_mul hn1 hn2]
    rw [h1, h2]
  have hc :
      (Polynomial.C (t ^ 2) * 1).natDegree < 2 := by
    calc
      (Polynomial.C (t ^ 2) * 1).natDegree ≤ 0 := by
        simp
      _ < 2 := by norm_num
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hm
  · simp [hm]

theorem P3_natDegree (d0 d1 d2 d3 t : ℂ) :
    (P3 d0 d1 d2 d3 t).natDegree = 3 := by
  unfold P3
  have h1 : (Polynomial.C d2 - Polynomial.X).natDegree = 1 :=
    C_sub_X_natDegree d2
  have h2 : (P2 d0 d1 d2 d3 t).natDegree = 2 :=
    P2_natDegree d0 d1 d2 d3 t
  have hn1 : Polynomial.C d2 - Polynomial.X ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h1] at hh
    norm_num at hh
  have hn2 : P2 d0 d1 d2 d3 t ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h2] at hh
    norm_num at hh
  have hm :
      ((Polynomial.C d2 - Polynomial.X) *
        P2 d0 d1 d2 d3 t).natDegree = 3 := by
    rw [Polynomial.natDegree_mul hn1 hn2]
    rw [h1, h2]
  have hc :
      (Polynomial.C (t ^ 2) *
        P1 d0 d1 d2 d3 t).natDegree < 3 := by
    calc
      (Polynomial.C (t ^ 2) *
        P1 d0 d1 d2 d3 t).natDegree
          ≤ (Polynomial.C (t ^ 2)).natDegree +
              (P1 d0 d1 d2 d3 t).natDegree := by
                exact Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by
            simp [P1_natDegree]
      _ < 3 := by norm_num
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hm
  · rw [hm]
    exact hc

theorem P4_natDegree (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).natDegree = 4 := by
  unfold P4
  have h1 : (Polynomial.C d3 - Polynomial.X).natDegree = 1 :=
    C_sub_X_natDegree d3
  have h2 : (P3 d0 d1 d2 d3 t).natDegree = 3 :=
    P3_natDegree d0 d1 d2 d3 t
  have hn1 : Polynomial.C d3 - Polynomial.X ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h1] at hh
    norm_num at hh
  have hn2 : P3 d0 d1 d2 d3 t ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [h2] at hh
    norm_num at hh
  have hm :
      ((Polynomial.C d3 - Polynomial.X) *
        P3 d0 d1 d2 d3 t).natDegree = 4 := by
    rw [Polynomial.natDegree_mul hn1 hn2]
    rw [h1, h2]
  have hc :
      (Polynomial.C (t ^ 2) *
        P2 d0 d1 d2 d3 t).natDegree < 4 := by
    calc
      (Polynomial.C (t ^ 2) *
        P2 d0 d1 d2 d3 t).natDegree
          ≤ (Polynomial.C (t ^ 2)).natDegree +
              (P2 d0 d1 d2 d3 t).natDegree := by
                exact Polynomial.natDegree_mul_le
      _ ≤ 0 + 2 := by
            simp [P2_natDegree]
      _ < 4 := by norm_num
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hm
  · rw [hm]
    exact hc

theorem P4_natDegree_eq_four (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).natDegree = 4 := by
  exact P4_natDegree d0 d1 d2 d3 t

-- El Coeficient principal és u
theorem P4_leadingCoeff_eq_one
    (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff]
  rw [P4_natDegree_eq_four]
  exact P4_coeff_four d0 d1 d2 d3 t

-- Existeixen 4 arrels
theorem P4_exists_root
    (d0 d1 d2 d3 t : ℂ) :
    ∃ z : ℂ,
      (P4 d0 d1 d2 d3 t).eval z = 0 := by
  have hne : P4 d0 d1 d2 d3 t ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [P4_natDegree_eq_four] at hh
    simp at hh
  have hdegree :
      0 < (P4 d0 d1 d2 d3 t).degree := by
    rw [Polynomial.degree_eq_natDegree hne]
    rw [P4_natDegree_eq_four]
    norm_num
  obtain ⟨z, hz⟩ :=
    Complex.exists_root hdegree
  exact ⟨z, hz⟩

-- Obtenim primer autovalor
theorem existeix_autovalor
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ∃ z : ℂ,
      EsAutovalor Ec Ej ng n z := by
  obtain ⟨z, hz⟩ :=
    P4_exists_root
      (diagonalComplex Ec ng n 0)
      (diagonalComplex Ec ng n 1)
      (diagonalComplex Ec ng n 2)
      (diagonalComplex Ec ng n 3)
      (acoblament Ej)
  exact ⟨z,
    arrelP4_implica_autovalor
      Ec Ej ng n z hz⟩

-- Demostrem que totes les arrels de P4 són reals
theorem P4_arrel_es_real
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz : (P4
      (diagonalComplex Ec ng n 0)
      (diagonalComplex Ec ng n 1)
      (diagonalComplex Ec ng n 2)
      (diagonalComplex Ec ng n 3)
      (acoblament Ej)).eval z = 0) :
    z.im = 0 := by
  have hauto :
      EsAutovalor Ec Ej ng n z :=
    (autovalor_iff_arrelP4 Ec Ej ng n z).mpr hz
  exact autovalor_real Ec Ej ng n z hauto

-- i totes elles tenen part imaginaria nul·la
theorem totes_les_arrels_P4_son_reals
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ∀ z : ℂ,
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0 →
      z.im = 0 := by
  intro z hz
  exact P4_arrel_es_real Ec Ej ng n z hz

-- Definim  el polinomi concret del transmon
noncomputable def polinomiTransmon4
    (Ec Ej ng : ℝ)
    (n : ℤ) : Polynomial ℂ :=
  P4
    (diagonalComplex Ec ng n 0)
    (diagonalComplex Ec ng n 1)
    (diagonalComplex Ec ng n 2)
    (diagonalComplex Ec ng n 3)
    (acoblament Ej)

-- i demostrem que té grau 4
theorem polinomiTransmon4_natDegree
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (polinomiTransmon4 Ec Ej ng n).natDegree = 4 := by
  unfold polinomiTransmon4
  exact P4_natDegree_eq_four _ _ _ _ _

-- junt a que és monic:
theorem P4_isMonic
    (d0 d1 d2 d3 t : ℂ) :
    (P4 d0 d1 d2 d3 t).Monic := by
  change (P4 d0 d1 d2 d3 t).leadingCoeff = 1
  rw [← Polynomial.coeff_natDegree]
  rw [P4_natDegree_eq_four]
  exact P4_coeff_four d0 d1 d2 d3 t

theorem polinomiTransmon4_monic
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (polinomiTransmon4 Ec Ej ng n).Monic := by
  unfold polinomiTransmon4
  exact P4_isMonic _ _ _ _ _

-- Definim multiconjunt d'arrels
noncomputable def arrelsTransmon4
    (Ec Ej ng : ℝ)
    (n : ℤ) : Multiset ℂ :=
  (polinomiTransmon4 Ec Ej ng n).roots

-- Demostrem que té 4 elements
theorem polinomiTransmon4_splits
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (polinomiTransmon4 Ec Ej ng n).Splits := by
  exact (Complex.isAlgClosed.splits _)

private theorem roots_map_X_sub_C (m : Multiset ℂ) :
    (Multiset.map
      (fun x : ℂ => Polynomial.X - Polynomial.C x) m).bind
        Polynomial.roots =
      m.bind (fun x : ℂ => ({x} : Multiset ℂ)) := by
  induction m using Multiset.induction_on with
  | empty =>
      simp
  | cons a s ih =>
      rw [Multiset.map_cons]
      rw [Multiset.cons_bind]
      rw [Polynomial.roots_X_sub_C]
      rw [Multiset.cons_bind]
      rw [ih]

theorem arrelsTransmon4_card
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (arrelsTransmon4 Ec Ej ng n).card = 4 := by
  unfold arrelsTransmon4
  let p := polinomiTransmon4 Ec Ej ng n
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [polinomiTransmon4_natDegree] at hh
    norm_num at hh
  have hdeg : p.natDegree = 4 := by
    exact polinomiTransmon4_natDegree Ec Ej ng n
  have hs : p.Splits := by
    exact polinomiTransmon4_splits Ec Ej ng n
  obtain ⟨m, hm⟩ :=
    Polynomial.splits_iff_exists_multiset.mp hs
  have hm' :
      p = Polynomial.C p.leadingCoeff *
        (Multiset.map
          (fun x : ℂ => Polynomial.X - Polynomial.C x) m).prod := by
    exact hm
  have hm0 :
      0 ∉ Multiset.map
        (fun x : ℂ => Polynomial.X - Polynomial.C x) m := by
    intro h
    simp only [Multiset.mem_map] at h
    obtain ⟨a, ha, hzero⟩ := h
    have hh := congrArg
      (fun q : Polynomial ℂ => q.coeff 1) hzero
    simp at hh
  have hroots :
      p.roots =
        m.bind (fun x : ℂ => ({x} : Multiset ℂ)) := by
    rw [hm']
    rw [Polynomial.roots_mul]
    · simp only [Polynomial.roots_C, Multiset.zero_add]
      rw [Polynomial.roots_multiset_prod]
      · exact roots_map_X_sub_C m
      · exact hm0
    · intro h
      apply hp
      rw [hm']
      exact h
  have hcard : m.card = 4 := by
    have hprod :
        ((Multiset.map
          (fun x : ℂ => Polynomial.X - Polynomial.C x) m).prod).natDegree
          = m.card := by
      rw [Polynomial.natDegree_multiset_prod
        (Multiset.map
          (fun x : ℂ => Polynomial.X - Polynomial.C x) m)
        hm0]
      simp
    have hmul :
        p.natDegree =
          ((Multiset.map
            (fun x : ℂ => Polynomial.X - Polynomial.C x) m).prod).natDegree := by
      have hC : Polynomial.C p.leadingCoeff ≠ 0 := by
        intro hc
        apply hp
        rw [hm', hc]
        simp
      have hq :
          (Multiset.map
            (fun x : ℂ => Polynomial.X - Polynomial.C x) m).prod ≠ 0 := by
        intro hq
        apply hp
        rw [hm', hq]
        simp
      rw [hm']
      rw [Polynomial.natDegree_mul hC hq]
      simp
    rw [hmul] at hdeg
    rw [hprod] at hdeg
    exact hdeg
  rw [hroots]
  simp only [Multiset.card_bind]
  simpa [hcard]

-- Totes les arrels són reals
theorem arrelsTransmon4_son_reals
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz : z ∈ arrelsTransmon4 Ec Ej ng n) :
    z.im = 0 := by
  unfold arrelsTransmon4 at hz
  have hp :
      polinomiTransmon4 Ec Ej ng n ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    rw [polinomiTransmon4_natDegree] at hh
    norm_num at hh
  have heval :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0 := by
    exact (Polynomial.mem_roots hp).mp hz
  unfold polinomiTransmon4 at heval
  exact P4_arrel_es_real Ec Ej ng n z heval

-- Vector propi no nul no pot tindre primera component nula
theorem eigenvector_first_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    ψ 0 ≠ 0 := by
  intro hzero
  have hc : ((Ej / 2 : ℝ) : ℂ) ≠ 0 := by
    norm_num [hEj]
  have h0 := congrFun heigen 0
  rw [Hamiltonia4_apply_zero] at h0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  simp [hzero] at h0
  have hpsi1 : ψ 1 = 0 := by
    rcases h0 with hEj0 | hpsi1
    · exact False.elim (hEj hEj0)
    · exact hpsi1
  have h1 := congrFun heigen 1
  rw [Hamiltonia4_apply_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  simp [hzero, hpsi1] at h1
  have hpsi2 : ψ 2 = 0 := by
    rcases h1 with hEj0 | hpsi2
    · exact False.elim (hEj hEj0)
    · exact hpsi2
  have h2 := congrFun heigen 2
  rw [Hamiltonia4_apply_two] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  simp [hpsi1, hpsi2] at h2
  have hpsi3 : ψ 3 = 0 := by
    rcases h2 with hEj0 | hpsi3
    · exact False.elim (hEj hEj0)
    · exact hpsi3
  apply hψ
  ext k
  fin_cases k
  · exact hzero
  · exact hpsi1
  · exact hpsi2
  · exact hpsi3

-- Lema de proporcionalitat
theorem eigenvectors_proportional
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ) :
    ∃ c : ℂ, φ = c • ψ := by
  have hψ0 :
      ψ 0 ≠ 0 :=
    eigenvector_first_ne_zero Ec Ej ng n z ψ hEj hψ hψeig

  let c := φ 0 / ψ 0
  let χ : Estat4 := φ - c • ψ

  have hχeig :
      Hamiltonia4 Ec Ej ng n χ = z • χ := by
    simp only [χ, map_sub, map_smul]
    rw [hφeig, hψeig]
    simp only [smul_sub]
    congr 1
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

  have hχ0 : χ 0 = 0 := by
    simp [χ, c]
    field_simp
    <;> ring

  have hχzero : χ = 0 := by
    by_contra h
    have := eigenvector_first_ne_zero
      Ec Ej ng n z χ hEj h hχeig
    exact this hχ0

  refine ⟨c, ?_⟩
  have : φ - c • ψ = 0 := hχzero
  exact sub_eq_zero.mp this

-- Unicitat vector propi
theorem eigenvector_normalized_unique
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = 1)
    (hφ0 : φ 0 = 1) :
    ψ = φ := by
  obtain ⟨c, hc⟩ :=
    eigenvectors_proportional
      Ec Ej ng n z ψ φ hEj
      (by
        intro h
        have := congrFun h 0
        rw [hψ0] at this
        norm_num at this)
      hψeig hφeig
  have hc0 := congrFun hc 0
  simp only [Pi.smul_apply, smul_eq_mul] at hc0
  rw [hψ0, hφ0] at hc0
  simp at hc0
  subst c
  simpa using hc.symm

-- Tot vector propi no nul es pot normalitzar
theorem eigenvector_normalitzable
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    ∃ φ : Estat4,
      Hamiltonia4 Ec Ej ng n φ = z • φ ∧
      φ 0 = 1 := by
  have hψ0 :
      ψ 0 ≠ 0 :=
    eigenvector_first_ne_zero
      Ec Ej ng n z ψ hEj hψ heigen
  refine ⟨(ψ 0)⁻¹ • ψ, ?_, ?_⟩
  · calc
      Hamiltonia4 Ec Ej ng n ((ψ 0)⁻¹ • ψ)
          = (ψ 0)⁻¹ • Hamiltonia4 Ec Ej ng n ψ := by
              exact map_smul (Hamiltonia4 Ec Ej ng n) _ _
      _ = (ψ 0)⁻¹ • (z • ψ) := by
            rw [heigen]
      _ = z • ((ψ 0)⁻¹ • ψ) := by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
  · simp [hψ0]

-- Linealitat del producte intern
theorem producteIntern4_smul_right
    (c : ℂ)
    (ψ φ : Estat4) :
    producteIntern4 ψ (c • φ) =
      c * producteIntern4 ψ φ := by
  simp [producteIntern4, Finset.mul_sum,
    mul_assoc, mul_comm]

theorem producteIntern4_smul_left
    (c : ℂ)
    (ψ φ : Estat4) :
    producteIntern4 (c • ψ) φ =
      star c * producteIntern4 ψ φ := by
  simp [producteIntern4, Finset.mul_sum, mul_left_comm, mul_comm]

-- Autovalors reals i conjugació
theorem complex_star_eq_of_im_eq_zero
    (z : ℂ)
    (hz : z.im = 0) :
    star z = z := by
  apply Complex.ext
  · simp
  · simp [hz]

-- Ortogonalitat autovectors
theorem eigenvectors_orthogonal_of_distinct
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z w : ℂ)
    (ψ φ : Estat4)
    (hz : z.im = 0)
    (hzw : z ≠ w)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = w • φ) :
    producteIntern4 ψ φ = 0 := by
  have hself :=
    Hamiltonia4_selfAdjoint
      Ec Ej ng n ψ φ
  rw [hφeig, hψeig] at hself
  rw [producteIntern4_smul_right,
      producteIntern4_smul_left] at hself
  rw [complex_star_eq_of_im_eq_zero z hz] at hself
  have hfactor :
      (w - z) * producteIntern4 ψ φ = 0 := by
    linear_combination hself
  have hne : w - z ≠ 0 := by
    exact sub_ne_zero.mpr (Ne.symm hzw)
  exact (mul_eq_zero.mp hfactor).resolve_left hne

-- El producte intern d'un vector no nul no és zero
theorem producteIntern4_self_ne_zero
    (ψ : Estat4)
    (hψ : ψ ≠ 0) :
    producteIntern4 ψ ψ ≠ 0 := by
  intro hzero
  have hpos :=
    producteIntern4_self_pos ψ hψ
  rw [hzero] at hpos
  norm_num at hpos

-- Els autovectors ortogonals no nuls són diferents
theorem eigenvectors_distinct
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z w : ℂ)
    (ψ φ : Estat4)
    (hψ : ψ ≠ 0)
    (_hφ : φ ≠ 0)
    (hz : z.im = 0)
    (hzw : z ≠ w)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = w • φ) :
    ψ ≠ φ := by
  intro heq
  have horth :=
    eigenvectors_orthogonal_of_distinct
      Ec Ej ng n z w ψ φ
      hz hzw hψeig hφeig
  rw [heq] at horth
  exact
    (producteIntern4_self_ne_zero ψ hψ) (by
      simpa [heq] using horth)

-- Autovalors són sinmples:

-- Definició espai propi
def espaiPropi
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ) :
    Submodule ℂ Estat4 where

  carrier :=
    { ψ | Hamiltonia4 Ec Ej ng n ψ = z • ψ }

  zero_mem' := by
    simp

  add_mem' := by
    intro ψ φ hψ hφ
    change Hamiltonia4 Ec Ej ng n ψ = z • ψ at hψ
    change Hamiltonia4 Ec Ej ng n φ = z • φ at hφ
    change Hamiltonia4 Ec Ej ng n (ψ + φ) = z • (ψ + φ)
    rw [map_add, hψ, hφ]
    simp

  smul_mem' := by
    intro c ψ hψ
    change Hamiltonia4 Ec Ej ng n ψ = z • ψ at hψ
    change Hamiltonia4 Ec Ej ng n (c • ψ) = z • (c • ψ)
    rw [map_smul, hψ]
    simp [smul_smul, mul_comm]

-- Caracterització elements espai propi
theorem mem_espaiPropi_iff
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4) :
    ψ ∈ espaiPropi Ec Ej ng n z ↔
      Hamiltonia4 Ec Ej ng n ψ = z • ψ := by
  rfl

-- Cada espai propi està general per un unic autovector
theorem espaiPropi_generat_per_un_vector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (ψ : Estat4)
    (hψ : ψ ∈ espaiPropi Ec Ej ng n z)
    (hψne : ψ ≠ 0) :
    ∀ φ ∈ espaiPropi Ec Ej ng n z,
      ∃ c : ℂ, φ = c • ψ := by
  intro φ hφ
  have hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ :=
    (mem_espaiPropi_iff Ec Ej ng n z ψ).mp hψ
  have hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ :=
    (mem_espaiPropi_iff Ec Ej ng n z φ).mp hφ
  exact eigenvectors_proportional
    Ec Ej ng n z ψ φ
    hEj hψne hψeig hφeig

-- Existix un autovector normalitzat per a cada arrel
theorem arrelP4_implica_autovector_normalitzat
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hz :
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0) :
    ∃ ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  have hauto :
      EsAutovalor Ec Ej ng n z :=
    (autovalor_iff_arrelP4 Ec Ej ng n z).mpr hz
  rcases hauto with ⟨ψ, hψ, heigen⟩
  exact eigenvector_normalitzable
    Ec Ej ng n z ψ hEj hψ heigen

-- Unicitat autovector normalitzat
theorem arrelP4_autovector_normalitzat_unic
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (_hz :
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0)
    (ψ φ : Estat4)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = 1)
    (hφ0 : φ 0 = 1) :
    ψ = φ := by
  exact eigenvector_normalized_unique
    Ec Ej ng n z ψ φ hEj
    hψeig hφeig hψ0 hφ0

-- Definim la norma del vector
noncomputable def normaQuadrada4
    (ψ : Estat4) : ℝ :=
  (producteIntern4 ψ ψ).re

noncomputable def norma4
    (ψ : Estat4) : ℝ :=
  Real.sqrt (normaQuadrada4 ψ)

-- Demostració de que és estrictament positiva
theorem normaQuadrada4_pos
    (ψ : Estat4)
    (hψ : ψ ≠ 0) :
    0 < normaQuadrada4 ψ := by
  exact producteIntern4_self_pos ψ hψ

theorem norma4_pos
    (ψ : Estat4)
    (hψ : ψ ≠ 0) :
    0 < norma4 ψ := by
  unfold norma4
  exact Real.sqrt_pos.mpr
    (normaQuadrada4_pos ψ hψ)

-- Construcció autovector normalitzat
noncomputable def estatNormalitzat4
    (ψ : Estat4)
    (_hψ : ψ ≠ 0) : Estat4 :=
  ((↑(1 / norma4 ψ) : ℂ)) • ψ

-- La normalització concerva l'equació propia
theorem estatNormalitzat4_es_autovector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (hψ : ψ ≠ 0)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    Hamiltonia4 Ec Ej ng n
        (estatNormalitzat4 ψ hψ) =
      z • estatNormalitzat4 ψ hψ := by
  unfold estatNormalitzat4
  rw [map_smul]
  rw [heigen]
  simp only [smul_smul]
  congr 1
  ring

-- Producte intern és nombre real
theorem producteIntern4_self_im_eq_zero
    (ψ : Estat4) :
    (producteIntern4 ψ ψ).im = 0 := by
  have h := producteIntern4_self_conj ψ
  have him := congrArg Complex.im h
  have him' :
      -(producteIntern4 ψ ψ).im =
        (producteIntern4 ψ ψ).im := by
    simpa using him
  linarith

-- Identificació producte intern amb part real
theorem producteIntern4_self_eq_ofReal
    (ψ : Estat4) :
    producteIntern4 ψ ψ =
      (normaQuadrada4 ψ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [normaQuadrada4,
      producteIntern4_self_im_eq_zero]

-- Norma elevada al quadrat
theorem norma4_sq
    (ψ : Estat4)
    (hψ : ψ ≠ 0) :
    (norma4 ψ)^2 =
      normaQuadrada4 ψ := by
  unfold norma4
  exact Real.sq_sqrt
    (le_of_lt (normaQuadrada4_pos ψ hψ))

-- NORMA UNITARIA
theorem estatNormalitzat4_norma_unitaria
    (ψ : Estat4)
    (hψ : ψ ≠ 0) :
    producteIntern4
      (estatNormalitzat4 ψ hψ)
      (estatNormalitzat4 ψ hψ) = 1 := by
  unfold estatNormalitzat4
  rw [producteIntern4_smul_left]
  rw [producteIntern4_smul_right]
  rw [producteIntern4_self_eq_ofReal]
  have hn : norma4 ψ ≠ 0 :=
    ne_of_gt (norma4_pos ψ hψ)
  have hnorma :
      normaQuadrada4 ψ = (norma4 ψ) ^ 2 := by
    symm
    exact norma4_sq ψ hψ
  rw [hnorma]
  have hr : (↑(norma4 ψ) : ℂ) ≠ 0 := by
    exact_mod_cast hn
  have hstar :
      star (↑(1 / norma4 ψ) : ℂ) =
        ↑(1 / norma4 ψ) := by
    norm_num
  rw [hstar]
  push_cast
  field_simp

-- Ortogonalitat post normalització
theorem estatNormalitzat4_ortogonals
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z w : ℂ)
    (ψ φ : Estat4)
    (hψ : ψ ≠ 0)
    (hφ : φ ≠ 0)
    (hz : z.im = 0)
    (hzw : z ≠ w)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = w • φ) :
    producteIntern4
      (estatNormalitzat4 ψ hψ)
      (estatNormalitzat4 φ hφ) = 0 := by
  have horth :=
    eigenvectors_orthogonal_of_distinct
      Ec Ej ng n z w ψ φ
      hz hzw hψeig hφeig
  unfold estatNormalitzat4
  rw [producteIntern4_smul_left]
  rw [producteIntern4_smul_right]
  rw [horth]
  simp

-- Ortonormalitat de la familia
theorem familia_autovectors_ortonormal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (ψ : Fin 4 → Estat4)
    (hψ : ∀ i, ψ i ≠ 0)
    (hz : ∀ i, (z i).im = 0)
    (hinj : Function.Injective z)
    (heigen :
      ∀ i,
        Hamiltonia4 Ec Ej ng n (ψ i) =
          z i • ψ i) :
    ∀ i j,
      producteIntern4
        (estatNormalitzat4 (ψ i) (hψ i))
        (estatNormalitzat4 (ψ j) (hψ j)) =
        if i = j then 1 else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only
    exact estatNormalitzat4_norma_unitaria
      (ψ i) (hψ i)
  · have hzw : z i ≠ z j := by
      intro heq
      apply hij
      exact hinj heq
    rw [ite_eq_right hij]
    exact estatNormalitzat4_ortogonals
      Ec Ej ng n (z i) (z j)
      (ψ i) (ψ j)
      (hψ i) (hψ j)
      (hz i) hzw
      (heigen i) (heigen j)

-- Familia normalitzada
noncomputable def familiaNormalitzada4
    (ψ : Fin 4 → Estat4)
    (hψ : ∀ i, ψ i ≠ 0) :
    Fin 4 → Estat4 :=
  fun i => estatNormalitzat4 (ψ i) (hψ i)

-- Demostració de que familia és ortonormal
theorem familiaNormalitzada4_ortonormal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (ψ : Fin 4 → Estat4)
    (hψ : ∀ i, ψ i ≠ 0)
    (hz : ∀ i, (z i).im = 0)
    (hinj : Function.Injective z)
    (heigen :
      ∀ i,
        Hamiltonia4 Ec Ej ng n (ψ i) =
          z i • ψ i) :
    ∀ i j,
      producteIntern4
        (familiaNormalitzada4 ψ hψ i)
        (familiaNormalitzada4 ψ hψ j) =
        if i = j then 1 else 0 := by
  intro i j
  exact familia_autovectors_ortonormal
    Ec Ej ng n z ψ hψ hz hinj heigen i j

-- Construcció combinació lineal
noncomputable def combinacioFamilia4
    (ψ : Fin 4 → Estat4)
    (c : Fin 4 → ℂ) : Estat4 :=
  ∑ i : Fin 4, c i • ψ i

-- Linealitat del producte intern respecte d'una suma
theorem producteIntern4_sum_right
    (ψ : Estat4)
    (φ : Fin 4 → Estat4) :
    producteIntern4 ψ (∑ i : Fin 4, φ i) =
      ∑ i : Fin 4, producteIntern4 ψ (φ i) := by
  classical
  unfold producteIntern4
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

-- Resultat central: Identitat d'extracció dels coeficients
theorem producteIntern4_extreu_coeficient
    (v : Fin 4 → Estat4)
    (c : Fin 4 → ℂ)
    (j : Fin 4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    producteIntern4 (v j)
      (∑ i : Fin 4, c i • v i) = c j := by
  rw [producteIntern4_sum_right]
  simp_rw [producteIntern4_smul_right]
  rw [Finset.sum_eq_single j]
  · simp [hortho]
  · intro i hi hne
    rw [hortho j i]
    simp [Ne.symm hne]
  · simp

-- Idependència lineal de familia ortonormal
theorem coeficients_zero_of_suma_zero
    (v : Fin 4 → Estat4)
    (c : Fin 4 → ℂ)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (hsum :
      (∑ i : Fin 4, c i • v i) = 0) :
    ∀ j, c j = 0 := by
  intro j
  have h :=
    congrArg (producteIntern4 (v j)) hsum
  rw [producteIntern4_extreu_coeficient
    v c j hortho] at h
  calc
    c j = producteIntern4 (v j) 0 := h
    _ = 0 := by
      simp [producteIntern4]

-- Demostració que coeficients formen vector nul
theorem coeficients_funcio_zero_of_suma_zero
    (v : Fin 4 → Estat4)
    (c : Fin 4 → ℂ)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (hsum :
      (∑ i : Fin 4, c i • v i) = 0) :
    c = 0 := by
  funext j
  exact coeficients_zero_of_suma_zero
    v c hortho hsum j

-- Combinació de familia de vectors com a aplicació lineal
noncomputable def aplicacioCoordenades4
    (v : Fin 4 → Estat4) :
    (Fin 4 → ℂ) →ₗ[ℂ] Estat4 where
  toFun := fun c =>
    combinacioFamilia4 v c
  map_add' := by
    intro c d
    classical
    unfold combinacioFamilia4
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' := by
    intro a c
    classical
    unfold combinacioFamilia4
    simp [Finset.smul_sum, smul_smul]

-- Demostració de injectivitat
theorem aplicacioCoordenades4_injective
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    Function.Injective
      (aplicacioCoordenades4 v) := by
  intro c d hcd
  have hzero :
      aplicacioCoordenades4 v (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  have hsum :
      (∑ i : Fin 4, (c - d) i • v i) = 0 := by
    simpa [aplicacioCoordenades4,
      combinacioFamilia4] using hzero
  have hcoef :=
    coeficients_funcio_zero_of_suma_zero
      v (c - d) hortho hsum
  have hcd_point : ∀ i, c i - d i = 0 := by
    intro i
    exact congrFun hcoef i
  funext i
  exact sub_eq_zero.mp (hcd_point i)

-- Injectivitat implica bijectivitat en dimensió finita
theorem aplicacioCoordenades4_surjective
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    Function.Surjective
      (aplicacioCoordenades4 v) := by
  apply LinearMap.injective_iff_surjective.mp
  exact aplicacioCoordenades4_injective v hortho

-- Equivalència lineal
noncomputable def equivalenciaCoordenades4
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    (Fin 4 → ℂ) ≃ₗ[ℂ] Estat4 :=
  LinearEquiv.ofBijective
    (aplicacioCoordenades4 v)
    ⟨
      aplicacioCoordenades4_injective
        v hortho,
      aplicacioCoordenades4_surjective
        v hortho
    ⟩

-- Caracterització equivalènica
theorem equivalenciaCoordenades4_apply
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (c : Fin 4 → ℂ) :
    equivalenciaCoordenades4 v hortho c =
      ∑ i : Fin 4, c i • v i := by
  rfl

-- Definim operador diagonal
noncomputable def operadorDiagonal4
    (z : Fin 4 → ℂ) :
    Module.End ℂ (Fin 4 → ℂ) where

  toFun := fun c i => z i * c i

  map_add' := by
    intro c d
    ext i
    simp [mul_add]

  map_smul' := by
    intro a c
    ext i
    change z i * (a * c i) = a * (z i * c i)
    ring

-- Demostració entrellaçament hamiltonià i operador diagonal
theorem Hamiltonia4_intertwines_diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (v : Fin 4 → Estat4)
    (c : Fin 4 → ℂ)
    (heigen :
      ∀ i,
        Hamiltonia4 Ec Ej ng n (v i) =
          z i • v i) :
    Hamiltonia4 Ec Ej ng n
        (aplicacioCoordenades4 v c) =
      aplicacioCoordenades4 v
        (operadorDiagonal4 z c) := by
  classical
  change Hamiltonia4 Ec Ej ng n
      (combinacioFamilia4 v c) =
    combinacioFamilia4 v
      (fun i => z i * c i)
  unfold combinacioFamilia4
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, heigen i]
  simp only [smul_smul]
  congr 1
  ring

-- Obtenim representació diangonal
theorem Hamiltonia4_conjugat_diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (heigen :
      ∀ i,
        Hamiltonia4 Ec Ej ng n (v i) =
          z i • v i) :
    LinearMap.comp
      ((equivalenciaCoordenades4 v hortho).symm.toLinearMap)
      (LinearMap.comp
        (Hamiltonia4 Ec Ej ng n)
        (equivalenciaCoordenades4 v hortho).toLinearMap) =
      operadorDiagonal4 z := by
  apply LinearMap.ext
  intro c
  let U := equivalenciaCoordenades4 v hortho
  change
    U.symm (Hamiltonia4 Ec Ej ng n (U c)) =
      operadorDiagonal4 z c
  apply U.injective
  rw [LinearEquiv.apply_symm_apply]
  change
    Hamiltonia4 Ec Ej ng n
        (aplicacioCoordenades4 v c) =
      aplicacioCoordenades4 v
        (operadorDiagonal4 z c)
  exact Hamiltonia4_intertwines_diagonal
    Ec Ej ng n z v c heigen

-- Linealitat del producte intern respecte de la primera suma
theorem producteIntern4_sum_left
    (ψ : Fin 4 → Estat4)
    (φ : Estat4) :
    producteIntern4 (∑ i : Fin 4, ψ i) φ =
      ∑ i : Fin 4, producteIntern4 (ψ i) φ := by
  calc
    producteIntern4 (∑ i : Fin 4, ψ i) φ
        = star (producteIntern4 φ (∑ i : Fin 4, ψ i)) := by
            exact (producteIntern4_conj_symm _ _).symm
    _ = star (∑ i : Fin 4, producteIntern4 φ (ψ i)) := by
          rw [producteIntern4_sum_right]
    _ = ∑ i : Fin 4, star (producteIntern4 φ (ψ i)) := by
          change
            starRingEnd ℂ (∑ i : Fin 4, producteIntern4 φ (ψ i)) =
              ∑ i : Fin 4,
                starRingEnd ℂ (producteIntern4 φ (ψ i))
          exact map_sum (starRingEnd ℂ)
            (fun i : Fin 4 => producteIntern4 φ (ψ i))
            Finset.univ
    _ = ∑ i : Fin 4, producteIntern4 (ψ i) φ := by
          apply Finset.sum_congr rfl
          intro i hi
          exact producteIntern4_conj_symm φ (ψ i)

-- Definim el producte intern de les coordenades
def producteInternCoordenades4
    (c d : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, star (c i) * d i

-- Preservació del producte intern
theorem equivalenciaCoordenades4_preserva_producteIntern
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (c d : Fin 4 → ℂ) :
    producteIntern4
      (aplicacioCoordenades4 v c)
      (aplicacioCoordenades4 v d) =
    producteInternCoordenades4 c d := by
  classical
  change
    producteIntern4
      (∑ i : Fin 4, c i • v i)
      (∑ i : Fin 4, d i • v i) =
    ∑ i : Fin 4, star (c i) * d i
  rw [producteIntern4_sum_left]
  simp_rw [producteIntern4_smul_left]
  simp_rw [producteIntern4_sum_right]
  simp_rw [producteIntern4_smul_right]
  simp_rw [hortho]
  simp

-- COORDENADES EN BASE ORTONORMAL
theorem equivalenciaCoordenades4_symm_apply
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (ψ : Estat4)
    (i : Fin 4) :
    (equivalenciaCoordenades4 v hortho).symm ψ i =
      producteIntern4 (v i) ψ := by
  let c :=
    (equivalenciaCoordenades4 v hortho).symm ψ
  have hc :
      equivalenciaCoordenades4 v hortho c = ψ := by
    exact (equivalenciaCoordenades4 v hortho).apply_symm_apply ψ
  have hcoef :=
    producteIntern4_extreu_coeficient
      v c i hortho
  have h :=
    congrArg (fun ξ : Estat4 => producteIntern4 (v i) ξ) hc
  rw [equivalenciaCoordenades4_apply v hortho c] at h
  rw [hcoef] at h
  change c i = producteIntern4 (v i) ψ
  exact h

-- Identitat de Parseval
theorem parseval4
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (ψ : Estat4) :
    producteIntern4 ψ ψ =
      producteInternCoordenades4
        ((equivalenciaCoordenades4 v hortho).symm ψ)
        ((equivalenciaCoordenades4 v hortho).symm ψ) := by
  let c :=
    (equivalenciaCoordenades4 v hortho).symm ψ
  have hc :
      equivalenciaCoordenades4 v hortho c = ψ := by
    exact
      (equivalenciaCoordenades4 v hortho).apply_symm_apply ψ
  calc
    producteIntern4 ψ ψ =
        producteIntern4
          (equivalenciaCoordenades4 v hortho c)
          (equivalenciaCoordenades4 v hortho c) := by
            rw [hc]
    _ = producteInternCoordenades4 c c := by
          exact equivalenciaCoordenades4_preserva_producteIntern
            v hortho c c

-- Transformació inversa preserva el producte intern
theorem equivalenciaCoordenades4_symm_preserva_producteIntern
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (ψ φ : Estat4) :
    producteInternCoordenades4
      ((equivalenciaCoordenades4 v hortho).symm ψ)
      ((equivalenciaCoordenades4 v hortho).symm φ) =
    producteIntern4 ψ φ := by
  let c :=
    (equivalenciaCoordenades4 v hortho).symm ψ
  let d :=
    (equivalenciaCoordenades4 v hortho).symm φ
  have hc :
      equivalenciaCoordenades4 v hortho c = ψ := by
    exact (equivalenciaCoordenades4 v hortho).apply_symm_apply ψ
  have hd :
      equivalenciaCoordenades4 v hortho d = φ := by
    exact (equivalenciaCoordenades4 v hortho).apply_symm_apply φ
  rw [← hc, ← hd]
  simp only [LinearEquiv.symm_apply_apply]
  exact
    (equivalenciaCoordenades4_preserva_producteIntern
      v hortho c d).symm

-- Definim matriu CANVI de BASE
def matriuCanviBase4
    (v : Fin 4 → Estat4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun k i => v i k

-- Demostració U^\dagger U = I
theorem matriuCanviBase4_conjTranspose_mul
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    (matriuCanviBase4 v).conjTranspose *
      matriuCanviBase4 v = 1 := by
  ext i j
  change
    (∑ k : Fin 4,
      star (v i k) * v j k) =
      if i = j then 1 else 0
  simpa [producteIntern4] using
    hortho i j

-- Demostració Matriu Invertible
theorem matriuCanviBase4_mul_conjTranspose
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    (Matrix.conjTranspose (matriuCanviBase4 v)) *
      matriuCanviBase4 v = 1 := by
      ext i j
      simp only [Matrix.mul_apply, matriuCanviBase4,
        Matrix.conjTranspose_apply]
      change
        producteIntern4 (v i) (v j) =
          if i = j then 1 else 0
      exact hortho i j

theorem matriuCanviBase4_isUnit
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    IsUnit (matriuCanviBase4 v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  have h :=
    matriuCanviBase4_mul_conjTranspose
      v hortho
  have hdet' :=
    congrArg Matrix.det h
  rw [Matrix.det_mul] at hdet'
  simp only [Matrix.det_one] at hdet'
  rw [hdet] at hdet'
  simp at hdet'

-- Demostració UU^\dagga = I
theorem matriuCanviBase4_mul_conjTranspose_inv
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0) :
    matriuCanviBase4 v *
      (matriuCanviBase4 v).conjTranspose = 1 := by
  let M := matriuCanviBase4 v
  have hunit : IsUnit M := by
    exact matriuCanviBase4_isUnit v hortho
  have hleft : M.conjTranspose * M = 1 := by
    exact matriuCanviBase4_conjTranspose_mul v hortho
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hM : M * M⁻¹ = 1 := by
    exact Matrix.mul_nonsing_inv M hdet
  have htranspose :
      M.conjTranspose = M⁻¹ := by
    have h₁ := hleft
    have h₂ := Matrix.nonsing_inv_mul M hdet
    calc
      M.conjTranspose = M.conjTranspose * (M * M⁻¹) := by
        rw [hM, mul_one]
      _ = (M.conjTranspose * M) * M⁻¹ := by
        rw [mul_assoc]
      _ = M⁻¹ := by
        rw [hleft, one_mul]
  calc
    M * M.conjTranspose = M * M⁻¹ := by
      rw [htranspose]
    _ = 1 := hM

-- Definim matriu diagonal autovalors
noncomputable def matriuDiagonal4
    (z : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal z

-- Elements són els esperats
theorem matriuDiagonal4_apply
    (z : Fin 4 → ℂ)
    (i j : Fin 4) :
    matriuDiagonal4 z i j =
      if i = j then z i else 0 := by
  simp [matriuDiagonal4, Matrix.diagonal]

-- Demostració HU = UD
theorem Hamiltonia4Matrix_mul_canviBase_eq
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (v : Fin 4 → Estat4)
    (heigen :
      ∀ j,
        Hamiltonia4 Ec Ej ng n (v j) =
          z j • v j) :
    Hamiltonia4Matrix Ec Ej ng n *
        matriuCanviBase4 v =
      matriuCanviBase4 v *
        matriuDiagonal4 z := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matriuCanviBase4, matriuDiagonal4,
    Matrix.diagonal]
  have he := congrFun (heigen j) i
  rw [Hamiltonia4_eq_matrix] at he
  simp only [Pi.smul_apply, smul_eq_mul] at he
  rw [he]
  simp only [Matrix.of_apply]
  simp [mul_comm]

-- Demostració diagonalització unitaria
theorem Hamiltonia4Matrix_diagonalitzacio_unitaria
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (v : Fin 4 → Estat4)
    (hortho :
      ∀ i k,
        producteIntern4 (v i) (v k) =
          if i = k then 1 else 0)
    (heigen :
      ∀ j,
        Hamiltonia4 Ec Ej ng n (v j) =
          z j • v j) :
    (matriuCanviBase4 v).conjTranspose *
      Hamiltonia4Matrix Ec Ej ng n *
      matriuCanviBase4 v =
        matriuDiagonal4 z := by
  calc
    (matriuCanviBase4 v).conjTranspose *
        Hamiltonia4Matrix Ec Ej ng n *
        matriuCanviBase4 v =
      (matriuCanviBase4 v).conjTranspose *
        (Hamiltonia4Matrix Ec Ej ng n *
          matriuCanviBase4 v) := by
            rw [Matrix.mul_assoc]
    _ = (matriuCanviBase4 v).conjTranspose *
        (matriuCanviBase4 v *
          matriuDiagonal4 z) := by
            rw [Hamiltonia4Matrix_mul_canviBase_eq
              Ec Ej ng n z v heigen]
    _ = ((matriuCanviBase4 v).conjTranspose *
        matriuCanviBase4 v) *
        matriuDiagonal4 z := by
            rw [Matrix.mul_assoc]
    _ = matriuDiagonal4 z := by
            rw [matriuCanviBase4_conjTranspose_mul
              v hortho]
            simp

-- Cada arrel del polinomi és un autovalor
theorem arrelP4_existeix_autovector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0) :
    ∃ ψ : Estat4,
      ψ ≠ 0 ∧
      Hamiltonia4 Ec Ej ng n ψ = z • ψ := by
  have ha :
      EsAutovalor Ec Ej ng n z :=
    (autovalor_iff_arrelP4 Ec Ej ng n z).mpr hz
  exact ha

-- Normalitzem l'autovector
theorem arrelP4_existeix_autovector_normalitzat
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hz :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0) :
    ∃ ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  obtain ⟨ψ, hψ, heigen⟩ :=
    arrelP4_existeix_autovector
      Ec Ej ng n z hz
  exact
    eigenvector_normalitzable
      Ec Ej ng n z ψ hEj hψ heigen

-- Unicitat de l'autovector normalitzat associat a una arrel
theorem arrelP4_autovector_normalitzat_unic_associat_arrel
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hz :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0)
    (ψ φ : Estat4)
    (hψ :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφ :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = 1)
    (hφ0 : φ 0 = 1) :
    ψ = φ := by
  exact
    eigenvector_normalized_unique
      Ec Ej ng n z ψ φ hEj hψ hφ hψ0 hφ0

-- Cada espai propi té dimensió com a maxim u
theorem espai_propi_dimensio_com_a_maxim_un
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (_hφ : φ ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ) :
    ∃ c : ℂ, φ = c • ψ := by
  exact
    eigenvectors_proportional
      Ec Ej ng n z ψ φ hEj hψ hψeig hφeig

-- Demostració que matriu és igual a transposta conjugada
theorem Hamiltonia4Matrix_conjTranspose_eq
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (Hamiltonia4Matrix Ec Ej ng n).conjTranspose =
      Hamiltonia4Matrix Ec Ej ng n := by
  ext i j
  exact Hamiltonia4Matrix_hermitian Ec Ej ng n i j

-- Definició propietat hermicitat
def EsHermitiana4
    (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  A.conjTranspose = A

theorem Hamiltonia4Matrix_esHermitiana
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    EsHermitiana4
      (Hamiltonia4Matrix Ec Ej ng n) := by
  exact Hamiltonia4Matrix_conjTranspose_eq Ec Ej ng n

-- L'acció del hamiltonià és el producte matriu-vector
theorem Hamiltonia4_eq_matrix_mulVec
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (ψ : Estat4) :
    Hamiltonia4 Ec Ej ng n ψ =
      (Hamiltonia4Matrix Ec Ej ng n).mulVec ψ := by
  ext i
  rw [Hamiltonia4_eq_matrix]
  simp [Matrix.mulVec, dotProduct]

-- Caracterització matricial autovalors
theorem Hamiltonia4_eigenvector_iff_matrix
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4) :
    Hamiltonia4 Ec Ej ng n ψ = z • ψ ↔
      (Hamiltonia4Matrix Ec Ej ng n).mulVec ψ =
        z • ψ := by
  rw [Hamiltonia4_eq_matrix_mulVec]

-- Conectem amb nucli de matriu característica
theorem eigenvector_iff_characteristic_kernel
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4) :
    Hamiltonia4 Ec Ej ng n ψ = z • ψ ↔
      (matriuCaracteristica Ec Ej ng n z).mulVec ψ = 0 := by
  rw [Hamiltonia4_eq_matrix_mulVec]
  unfold matriuCaracteristica
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [Matrix.one_mulVec]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    exact sub_eq_zero.mp h

-- Acoblaments consecutius són no nuls
theorem Hamiltonia4Matrix_01_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    Hamiltonia4Matrix Ec Ej ng n 0 1 ≠ 0 := by
  rw [Hamiltonia4Matrix_01]
  apply Complex.ofReal_ne_zero.mpr
  apply neg_ne_zero.mpr
  exact div_ne_zero hEj (by norm_num)

theorem Hamiltonia4Matrix_12_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    Hamiltonia4Matrix Ec Ej ng n 1 2 ≠ 0 := by
  rw [Hamiltonia4Matrix_12]
  apply Complex.ofReal_ne_zero.mpr
  apply neg_ne_zero.mpr
  exact div_ne_zero hEj (by norm_num)

theorem Hamiltonia4Matrix_23_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    Hamiltonia4Matrix Ec Ej ng n 2 3 ≠ 0 := by
  rw [Hamiltonia4Matrix_23]
  apply Complex.ofReal_ne_zero.mpr
  apply neg_ne_zero.mpr
  exact div_ne_zero hEj (by norm_num)

-- Formalització simplicitat geomètrica de manera matricial
theorem nucliCaracteristic_proporcional
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (hφ : φ ≠ 0)
    (hψkernel :
      (matriuCaracteristica Ec Ej ng n z).mulVec ψ = 0)
    (hφkernel :
      (matriuCaracteristica Ec Ej ng n z).mulVec φ = 0) :
    ∃ c : ℂ, φ = c • ψ := by
  apply espai_propi_dimensio_com_a_maxim_un
    Ec Ej ng n z ψ φ hEj hψ hφ
  · exact
      (eigenvector_iff_characteristic_kernel
        Ec Ej ng n z ψ).2 hψkernel
  · exact
      (eigenvector_iff_characteristic_kernel
        Ec Ej ng n z φ).2 hφkernel

-- Hermicitat
theorem Hamiltonia4Matrix_isHermitian_2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (Hamiltonia4Matrix Ec Ej ng n).IsHermitian := by
  exact Hamiltonia4Matrix_conjTranspose_eq Ec Ej ng n

-- Base espectral
noncomputable def baseEspectral4
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Fin 4 → Estat4 :=
  fun j =>
    ((Hamiltonia4Matrix_isHermitian_2
      Ec Ej ng n).eigenvectorBasis j).ofLp

noncomputable def autovalorsEspectrals4
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Fin 4 → ℂ :=
  fun j =>
    ((Hamiltonia4Matrix_isHermitian_2
      Ec Ej ng n).eigenvalues j : ℂ)

-- Demostració vectors són autovectors
theorem baseEspectral4_son_autovectors
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ∀ j,
      Hamiltonia4 Ec Ej ng n
        (baseEspectral4 Ec Ej ng n j) =
      autovalorsEspectrals4 Ec Ej ng n j •
        baseEspectral4 Ec Ej ng n j := by
  intro j
  rw [Hamiltonia4_eq_matrix_mulVec]
  simpa [baseEspectral4, autovalorsEspectrals4] using
    (Hamiltonia4Matrix_isHermitian_2
      Ec Ej ng n).mulVec_eigenvectorBasis j

-- Ortonormalitat base espectral
theorem baseEspectral4_ortonormal
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ∀ i j : Fin 4,
      producteIntern4
        (baseEspectral4 Ec Ej ng n i)
        (baseEspectral4 Ec Ej ng n j) =
        if i = j then 1 else 0 := by
  intro i j
  let b :=
    (Hamiltonia4Matrix_isHermitian_2
      Ec Ej ng n).eigenvectorBasis
  have h := OrthonormalBasis.inner_eq_ite b i j
  change
    (∑ k : Fin 4,
      star ((b i).ofLp k) *
        (b j).ofLp k) =
      if i = j then 1 else 0
  calc
    _ = ∑ k : Fin 4,
        (b j).ofLp k * star ((b i).ofLp k) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = inner ℂ (b i) (b j) := by
          rw [PiLp.inner_apply]
          apply Finset.sum_congr rfl
          intro k hk
          rfl
    _ = if i = j then 1 else 0 := h

-- Demostració autovectors són no nuls
theorem baseEspectral4_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i : Fin 4) :
    baseEspectral4 Ec Ej ng n i ≠ 0 := by
  intro hzero
  have h :=
    baseEspectral4_ortonormal Ec Ej ng n i i
  rw [hzero] at h
  unfold producteIntern4 at h
  simp at h

-- Vectors de la base espectral també són dos a dos diferents
theorem baseEspectral4_injective
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Function.Injective
      (baseEspectral4 Ec Ej ng n) := by
  intro i j hij
  by_contra hne
  have h_ij :=
    baseEspectral4_ortonormal
      Ec Ej ng n i j
  have h_ii :=
    baseEspectral4_ortonormal
      Ec Ej ng n i i
  rw [← hij] at h_ij
  simp only at h_ii
  simp only [ite_eq_right hne] at h_ij
  rw [h_ii] at h_ij
  norm_num at h_ij

-- Injectivitat funció autovalors
theorem autovalorsEspectrals4_injective
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    Function.Injective
      (autovalorsEspectrals4 Ec Ej ng n) := by
  intro i j hij
  by_contra hne
  let ψ := baseEspectral4 Ec Ej ng n i
  let φ := baseEspectral4 Ec Ej ng n j
  have hψ : ψ ≠ 0 := by
    exact baseEspectral4_ne_zero Ec Ej ng n i
  have hφ : φ ≠ 0 := by
    exact baseEspectral4_ne_zero Ec Ej ng n j
  have hψeig :
      Hamiltonia4 Ec Ej ng n ψ =
        autovalorsEspectrals4 Ec Ej ng n i • ψ := by
    exact baseEspectral4_son_autovectors Ec Ej ng n i
  have hφeig :
      Hamiltonia4 Ec Ej ng n φ =
        autovalorsEspectrals4 Ec Ej ng n j • φ := by
    exact baseEspectral4_son_autovectors Ec Ej ng n j
  have hφeig' :
      Hamiltonia4 Ec Ej ng n φ =
        autovalorsEspectrals4 Ec Ej ng n i • φ := by
    simpa [hij] using hφeig
  obtain ⟨c, hc⟩ :=
    eigenvectors_proportional
      Ec Ej ng n
      (autovalorsEspectrals4 Ec Ej ng n i)
      ψ φ hEj hψ hψeig hφeig'
  have horth :
      producteIntern4 φ ψ = 0 := by
    have h := baseEspectral4_ortonormal Ec Ej ng n j i
    have hji : j ≠ i := by
      intro hji
      exact hne hji.symm
    simpa [φ, ψ, hji] using h
  have hzero :
      producteIntern4 φ φ = 0 := by
    calc
      producteIntern4 φ φ =
          producteIntern4 φ (c • ψ) := by
            rw [hc]
      _ = c * producteIntern4 φ ψ := by
            rw [producteIntern4_smul_right]
      _ = 0 := by
            rw [horth]
            simp
  exact
    (producteIntern4_self_ne_zero φ hφ) hzero

-- Diagonalització unitaria concreta
theorem Hamiltonia4Matrix_diagonalitzacio_espectral
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (matriuCanviBase4
      (baseEspectral4 Ec Ej ng n)).conjTranspose *
      Hamiltonia4Matrix Ec Ej ng n *
      matriuCanviBase4
        (baseEspectral4 Ec Ej ng n) =
      matriuDiagonal4
        (autovalorsEspectrals4 Ec Ej ng n) := by
  exact Hamiltonia4Matrix_diagonalitzacio_unitaria
    Ec Ej ng n
    (autovalorsEspectrals4 Ec Ej ng n)
    (baseEspectral4 Ec Ej ng n)
    (baseEspectral4_ortonormal Ec Ej ng n)
    (baseEspectral4_son_autovectors Ec Ej ng n)

-- Cada autovalor espectral és una arrel del polinomi
theorem autovalorEspectral4_es_arrel
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (j : Fin 4) :
    (polinomiTransmon4 Ec Ej ng n).eval
        (autovalorsEspectrals4 Ec Ej ng n j) = 0 := by
  have hψ :
      baseEspectral4 Ec Ej ng n j ≠ 0 :=
    baseEspectral4_ne_zero Ec Ej ng n j
  have heigen :
      Hamiltonia4 Ec Ej ng n
        (baseEspectral4 Ec Ej ng n j) =
      autovalorsEspectrals4 Ec Ej ng n j •
        baseEspectral4 Ec Ej ng n j :=
    baseEspectral4_son_autovectors Ec Ej ng n j
  have hspec :
      EsAutovalor Ec Ej ng n
        (autovalorsEspectrals4 Ec Ej ng n j) := by
    exact ⟨baseEspectral4 Ec Ej ng n j,
      hψ, heigen⟩
  have hroot :=
    (autovalor_iff_arrelP4
      Ec Ej ng n
      (autovalorsEspectrals4 Ec Ej ng n j)).mp hspec
  simpa [polinomiTransmon4] using hroot

-- Els 4 autovalors formen un conjunt de cardinalitat 4
theorem autovalorsEspectrals4_card
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    (Finset.image
      (autovalorsEspectrals4 Ec Ej ng n)
      Finset.univ).card = 4 := by
  have hinj :=
    autovalorsEspectrals4_injective
      Ec Ej ng n hEj
  have hcard :
      (Finset.image
        (autovalorsEspectrals4 Ec Ej ng n)
        Finset.univ).card =
      Finset.univ.card :=
    (Finset.card_image_iff).2 (by
      intro i hi j hj hij
      exact hinj hij)
  calc
    (Finset.image
      (autovalorsEspectrals4 Ec Ej ng n)
      Finset.univ).card =
        Finset.univ.card := hcard
    _ = 4 := by simp

-- Conjunt d'arrels té com a màxim 4 elements
theorem arrelsTransmon4_toFinset_card_le
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ((polinomiTransmon4 Ec Ej ng n).roots).toFinset.card ≤ 4 := by
  let p := polinomiTransmon4 Ec Ej ng n
  have hpmonic : p.Monic := by
    exact polinomiTransmon4_monic Ec Ej ng n
  have hp0 : p ≠ 0 :=
    hpmonic.ne_zero
  have hdegree : p.natDegree = 4 := by
    exact polinomiTransmon4_natDegree Ec Ej ng n
  have hroots : p.roots.card ≤ 4 := by
    have h := Polynomial.card_roots hp0
    rw [Polynomial.degree_eq_natDegree hp0, hdegree] at h
    exact_mod_cast h
  calc
    p.roots.toFinset.card = p.roots.dedup.card := by
      rw [Multiset.card_toFinset]
    _ ≤ p.roots.card :=
      Multiset.card_le_card (Multiset.dedup_le p.roots)
    _ ≤ 4 := hroots

-- Les 4 arrels són arrels del polinomi
theorem autovalorsEspectrals4_subset_arrels
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Finset.image
      (autovalorsEspectrals4 Ec Ej ng n)
      Finset.univ ⊆
    (polinomiTransmon4 Ec Ej ng n).roots.toFinset := by
  let p := polinomiTransmon4 Ec Ej ng n
  have hpmonic : p.Monic := by
    exact polinomiTransmon4_monic Ec Ej ng n
  have hp0 : p ≠ 0 :=
    hpmonic.ne_zero
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots hp0]
  apply Polynomial.IsRoot.def.mpr
  have hroot :=
    autovalorEspectral4_es_arrel Ec Ej ng n j
  simpa [p, polinomiTransmon4] using hroot

-- Igualtat entre conjunt autovalors i conjunt arrels
theorem autovalorsEspectrals4_eq_arrels
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    Finset.image
      (autovalorsEspectrals4 Ec Ej ng n)
      Finset.univ =
    (polinomiTransmon4 Ec Ej ng n).roots.toFinset := by
  apply Finset.eq_of_subset_of_card_le
    (autovalorsEspectrals4_subset_arrels Ec Ej ng n)
  rw [autovalorsEspectrals4_card Ec Ej ng n hEj]
  exact arrelsTransmon4_toFinset_card_le Ec Ej ng n

-- Arrels polinomi són totes diferents
theorem arrelsTransmon4_nodup
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).roots.Nodup := by
  let p := polinomiTransmon4 Ec Ej ng n
  have hrootsCard : p.roots.card = 4 := by
    exact arrelsTransmon4_card Ec Ej ng n
  have hfinCard : p.roots.toFinset.card = 4 := by
    change
      (polinomiTransmon4 Ec Ej ng n).roots.toFinset.card = 4
    rw [← autovalorsEspectrals4_eq_arrels
      Ec Ej ng n hEj]
    exact autovalorsEspectrals4_card
      Ec Ej ng n hEj
  have hdedupCard : p.roots.dedup.card = 4 := by
    rw [← Multiset.card_toFinset]
    exact hfinCard
  have hle : p.roots.dedup ≤ p.roots :=
    Multiset.dedup_le p.roots
  have hcardle :
      p.roots.card ≤ p.roots.dedup.card := by
    rw [hrootsCard, hdedupCard]
  have heq :
      p.roots.dedup = p.roots :=
    Multiset.eq_of_le_of_card_le hle hcardle
  exact (Multiset.dedup_eq_self).mp heq

-- Factorització del polinomi com a producte dels factors associats a les seues arrels
theorem polinomiTransmon4_eq_prod_roots
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    polinomiTransmon4 Ec Ej ng n =
      (Multiset.map
        (fun x : ℂ =>
          Polynomial.X - Polynomial.C x)
        (polinomiTransmon4 Ec Ej ng n).roots).prod := by
  exact
    (polinomiTransmon4_splits Ec Ej ng n).eq_prod_roots_of_monic
      (polinomiTransmon4_monic Ec Ej ng n)

-- Les arrels del polinomi coincideixen, com a multiset, amb els quatre autovalors espectrals
theorem arrelsTransmon4_eq_multiset_autovalors
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).roots =
      (Finset.image
        (autovalorsEspectrals4 Ec Ej ng n)
        Finset.univ : Finset ℂ).val := by
  let p := polinomiTransmon4 Ec Ej ng n
  let s : Finset ℂ :=
    Finset.image
      (autovalorsEspectrals4 Ec Ej ng n)
      Finset.univ
  have hroots : p.roots.Nodup := by
    exact arrelsTransmon4_nodup Ec Ej ng n hEj
  have hfin : p.roots.toFinset = s := by
    exact (autovalorsEspectrals4_eq_arrels
      Ec Ej ng n hEj).symm
  have hdedup : p.roots.dedup = p.roots := by
    exact Multiset.dedup_eq_self.mpr hroots
  calc
    p.roots = p.roots.dedup := hdedup.symm
    _ = p.roots.toFinset.val := by
      exact (Multiset.toFinset_val p.roots).symm
    _ = s.val := by
      rw [hfin]

-- Factorització del polinomi en funció dels quatre
-- autovalors espectrals, com a producte de factors lineals.
theorem polinomiTransmon4_eq_prod_autovalors
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    polinomiTransmon4 Ec Ej ng n =
      (Multiset.map
        (fun x : ℂ =>
          Polynomial.X - Polynomial.C x)
        ((Finset.image
          (autovalorsEspectrals4 Ec Ej ng n)
          Finset.univ).val)).prod := by
  calc
    polinomiTransmon4 Ec Ej ng n =
        (Multiset.map
          (fun x : ℂ =>
            Polynomial.X - Polynomial.C x)
          (polinomiTransmon4 Ec Ej ng n).roots).prod := by
            exact polinomiTransmon4_eq_prod_roots Ec Ej ng n
    _ =
        (Multiset.map
          (fun x : ℂ =>
            Polynomial.X - Polynomial.C x)
          ((Finset.image
            (autovalorsEspectrals4 Ec Ej ng n)
            Finset.univ).val)).prod := by
              rw [arrelsTransmon4_eq_multiset_autovalors
                Ec Ej ng n hEj]

-- Factorització del polinomi com a producte
-- dels quatre factors associats als autovalors espectrals.
theorem polinomiTransmon4_eq_prod_autovalors_fin
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    polinomiTransmon4 Ec Ej ng n =
      ∏ j : Fin 4,
        (Polynomial.X -
          Polynomial.C
            (autovalorsEspectrals4 Ec Ej ng n j)) := by
  rw [polinomiTransmon4_eq_prod_autovalors
    Ec Ej ng n hEj]
  simp only [Finset.prod_map_val]
  have hinj :
      Set.InjOn
        (autovalorsEspectrals4 Ec Ej ng n)
        (↑(Finset.univ : Finset (Fin 4))) := by
    intro i hi j hj hij
    exact autovalorsEspectrals4_injective
      Ec Ej ng n hEj hij
  calc
    (Multiset.map
      (fun x : ℂ => Polynomial.X - Polynomial.C x)
      (Finset.image
        (autovalorsEspectrals4 Ec Ej ng n)
        Finset.univ).val).prod
        =
      ∏ x ∈ Finset.image
        (autovalorsEspectrals4 Ec Ej ng n) Finset.univ,
        (Polynomial.X - Polynomial.C x) := by
          rfl
    _ = ∏ j : Fin 4,
        (Polynomial.X -
          Polynomial.C (autovalorsEspectrals4 Ec Ej ng n j)) := by
          rw [Finset.prod_image hinj]

-- Avaluació del polinomi característic
-- com a producte dels quatre factors espectrals.
theorem polinomiTransmon4_eval_eq_prod_autovalors
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0)
    (z : ℂ) :
    (polinomiTransmon4 Ec Ej ng n).eval z =
      ∏ j : Fin 4,
        (z - autovalorsEspectrals4 Ec Ej ng n j) := by
  rw [polinomiTransmon4_eq_prod_autovalors_fin
    Ec Ej ng n hEj]
  rw [Polynomial.eval_prod]
  simp

-- Factorització del polinomi
theorem polinomiTransmon4_eval_eq_prod_autovalors_oposat
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0)
    (z : ℂ) :
    (polinomiTransmon4 Ec Ej ng n).eval z =
      ∏ j : Fin 4,
        (autovalorsEspectrals4 Ec Ej ng n j - z) := by
  rw [polinomiTransmon4_eval_eq_prod_autovalors
    Ec Ej ng n hEj z]
  calc
    (∏ j : Fin 4,
      (z - autovalorsEspectrals4 Ec Ej ng n j)) =
        ∏ j : Fin 4,
          ((-1 : ℂ) *
            (autovalorsEspectrals4 Ec Ej ng n j - z)) := by
              apply Finset.prod_congr rfl
              intro j hj
              ring
    _ =
        (∏ j : Fin 4, (-1 : ℂ)) *
          (∏ j : Fin 4,
            (autovalorsEspectrals4 Ec Ej ng n j - z)) := by
              rw [Finset.prod_mul_distrib]
    _ =
        ∏ j : Fin 4,
          (autovalorsEspectrals4 Ec Ej ng n j - z) := by
              norm_num

-- El polinomi característic del transmon és el producte dels quatre pivots d'eliminació.
theorem polinomiTransmon4_eval_eq_pivot_product
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).eval z =
      pivot0
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z *
      pivot1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z *
      pivot2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z *
      pivot3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z := by
  unfold polinomiTransmon4
  rw [P4_eval]
  exact (pivot_product_eq_D4
    (diagonalComplex Ec ng n 0)
    (diagonalComplex Ec ng n 1)
    (diagonalComplex Ec ng n 2)
    (diagonalComplex Ec ng n 3)
    (acoblament Ej) z hD1 hD2 hD3).symm

-- Les arrels del polinomi característic del transmon
-- són exactament els zeros del quart pivot.
theorem polinomiTransmon4_eval_eq_zero_iff_pivot3_eq_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).eval z = 0 ↔
      pivot3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0 := by
  unfold polinomiTransmon4
  rw [P4_eval]
  exact D4_eq_zero_iff_pivot3_eq_zero
    (diagonalComplex Ec ng n 0)
    (diagonalComplex Ec ng n 1)
    (diagonalComplex Ec ng n 2)
    (diagonalComplex Ec ng n 3)
    (acoblament Ej) z hD3

-- Les arrels del polinomi característic del transmon
-- coincideixen amb els zeros de la fracció contínua.
theorem polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).eval z = 0 ↔
      fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0 := by
  unfold polinomiTransmon4
  rw [P4_eval]
  exact D4_eq_zero_iff_fraccioContinua4_eq_zero
    (diagonalComplex Ec ng n 0)
    (diagonalComplex Ec ng n 1)
    (diagonalComplex Ec ng n 2)
    (diagonalComplex Ec ng n 3)
    (acoblament Ej) z hD1 hD2 hD3

-- Els zeros de la fracció contínua coincideixen
-- amb els zeros de l'últim pivot d'eliminació.
theorem fraccioContinua4_eq_zero_iff_pivot3_eq_zero
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    fraccioContinua4 d0 d1 d2 d3 t z = 0 ↔
      pivot3 d0 d1 d2 d3 t z = 0 := by
  exact
    (D4_eq_zero_iff_fraccioContinua4_eq_zero
      d0 d1 d2 d3 t z hD1 hD2 hD3).symm.trans
    (D4_eq_zero_iff_pivot3_eq_zero
      d0 d1 d2 d3 t z hD3)

-- Els zeros de la fracció contínua són exactament
-- els autovalors del Hamiltonià truncat.
theorem fraccioContinua4_eq_zero_iff_esAutovalor
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0
      ↔
    EsAutovalor Ec Ej ng n z := by
  constructor
  · intro hF
    apply arrelP4_existeix_autovector
    exact
      (polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
        Ec Ej ng n z hD1 hD2 hD3).mpr hF
  · intro hauto
    have hP :=
      autovalor_implica_arrelP4
        Ec Ej ng n z hauto
    exact
      (polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
        Ec Ej ng n z hD1 hD2 hD3).mp hP

-- La fracció contínua del transmon coincideix
-- exactament amb el quart pivot d'eliminació.
theorem fraccioContinua4_eq_pivot3
    (d0 d1 d2 d3 t z : ℂ)
    (hD1 : D1 d0 d1 d2 d3 t z ≠ 0)
    (hD2 : D2 d0 d1 d2 d3 t z ≠ 0)
    (hD3 : D3 d0 d1 d2 d3 t z ≠ 0) :
    fraccioContinua4 d0 d1 d2 d3 t z =
      pivot3 d0 d1 d2 d3 t z := by
  unfold pivot3
  exact
    (D4_div_D3_eq_fraccioContinua4
      d0 d1 d2 d3 t z hD1 hD2 hD3).symm

-- Cada zero de la fracció contínua del transmon
-- determina un autovector normalitzat del Hamiltonià.
theorem fraccioContinua4_implica_autovector_normalitzat
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hF :
      fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0) :
    ∃ ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  have hzP :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0 :=
    (polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
      Ec Ej ng n z hD1 hD2 hD3).mpr hF
  exact
    arrelP4_implica_autovector_normalitzat
      Ec Ej ng n z hEj hzP

-- Unicitat de l'autovector normalitzat associat
-- a un zero de la fracció contínua.
theorem fraccioContinua4_autovector_normalitzat_unic
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hF :
      fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0)
    (ψ φ : Estat4)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = 1)
    (hφ0 : φ 0 = 1) :
    ψ = φ := by
  have hzP :
      (P4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej)).eval z = 0 :=
    (P4_eval_eq_zero_iff_fraccioContinua4_eq_zero
      (diagonalComplex Ec ng n 0)
      (diagonalComplex Ec ng n 1)
      (diagonalComplex Ec ng n 2)
      (diagonalComplex Ec ng n 3)
      (acoblament Ej) z hD1 hD2 hD3).mpr hF
  exact
    arrelP4_autovector_normalitzat_unic
      Ec Ej ng n z hEj hzP
      ψ φ hψeig hφeig hψ0 hφ0

-- Primera equació component a component de l'equació pròpia.
theorem eigenvector_component_zero_relation
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    (((energiaDiagonal Ec ng n 0 : ℝ) : ℂ) - z) * ψ 0 =
      ((Ej / 2 : ℝ) : ℂ) * ψ 1 := by
  have h0 := congrFun heigen 0
  rw [Hamiltonia4_apply_zero] at h0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  linear_combination h0

-- Segona equació component a component de l'equació pròpia.
theorem eigenvector_component_one_relation
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    (((energiaDiagonal Ec ng n 1 : ℝ) : ℂ) - z) * ψ 1 =
      ((Ej / 2 : ℝ) : ℂ) * (ψ 0 + ψ 2) := by
  have h1 := congrFun heigen 1
  rw [Hamiltonia4_apply_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  linear_combination h1

-- Tercera equació component a component de l'equació pròpia.
theorem eigenvector_component_two_relation
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    (((energiaDiagonal Ec ng n 2 : ℝ) : ℂ) - z) * ψ 2 =
      ((Ej / 2 : ℝ) : ℂ) * (ψ 1 + ψ 3) := by
  have h2 := congrFun heigen 2
  rw [Hamiltonia4_apply_two] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  linear_combination h2

-- Quarta equació component a component de l'equació pròpia.
theorem eigenvector_component_three_relation
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    (((energiaDiagonal Ec ng n 3 : ℝ) : ℂ) - z) * ψ 3 =
      ((Ej / 2 : ℝ) : ℂ) * ψ 2 := by
  have h3 := congrFun heigen 3
  rw [Hamiltonia4_apply_three] at h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  linear_combination h3

-- La primera component determina la segona
-- per a dos autovectors del mateix autovalor.
theorem eigenvector_component_one_determined
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = φ 0) :
    ψ 1 = φ 1 := by
  have hψ :=
    eigenvector_component_zero_relation Ec Ej ng n z ψ hψeig
  have hφ :=
    eigenvector_component_zero_relation Ec Ej ng n z φ hφeig
  have hcoef :
      ((Ej / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero hEj (by norm_num))
  have hmul :
      ((Ej / 2 : ℝ) : ℂ) * ψ 1 =
        ((Ej / 2 : ℝ) : ℂ) * φ 1 := by
    calc
      ((Ej / 2 : ℝ) : ℂ) * ψ 1 =
          (((energiaDiagonal Ec ng n 0 : ℝ) : ℂ) - z) * ψ 0 :=
        hψ.symm
      _ =
          (((energiaDiagonal Ec ng n 0 : ℝ) : ℂ) - z) * φ 0 := by
        rw [hψ0]
      _ =
          ((Ej / 2 : ℝ) : ℂ) * φ 1 :=
        hφ
  exact mul_left_cancel₀ hcoef hmul

-- La primera component determina també la tercera.
theorem eigenvector_component_two_determined
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = φ 0) :
    ψ 2 = φ 2 := by
  have hψ1 :
      ψ 1 = φ 1 :=
    eigenvector_component_one_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  have hψ :=
    eigenvector_component_one_relation Ec Ej ng n z ψ hψeig
  have hφ :=
    eigenvector_component_one_relation Ec Ej ng n z φ hφeig
  have hcoef :
      ((Ej / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero hEj (by norm_num))
  have hsum :
      ψ 0 + ψ 2 = φ 0 + φ 2 := by
    apply mul_left_cancel₀ hcoef
    calc
      ((Ej / 2 : ℝ) : ℂ) * (ψ 0 + ψ 2) =
          (((energiaDiagonal Ec ng n 1 : ℝ) : ℂ) - z) * ψ 1 :=
        hψ.symm
      _ =
          (((energiaDiagonal Ec ng n 1 : ℝ) : ℂ) - z) * φ 1 := by
        rw [hψ1]
      _ =
          ((Ej / 2 : ℝ) : ℂ) * (φ 0 + φ 2) :=
        hφ
  have hsum' : ψ 0 + ψ 2 = ψ 0 + φ 2 := by
    rw [← hψ0] at hsum
    exact hsum
  exact add_left_cancel hsum'

-- La primera component determina també la quarta.
theorem eigenvector_component_three_determined
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = φ 0) :
    ψ 3 = φ 3 := by
  have hψ1 :
      ψ 1 = φ 1 :=
    eigenvector_component_one_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  have hψ2 :
      ψ 2 = φ 2 :=
    eigenvector_component_two_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  have hψ :=
    eigenvector_component_two_relation Ec Ej ng n z ψ hψeig
  have hφ :=
    eigenvector_component_two_relation Ec Ej ng n z φ hφeig
  have hcoef :
      ((Ej / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero hEj (by norm_num))
  have hsum :
      ψ 1 + ψ 3 = φ 1 + φ 3 := by
    apply mul_left_cancel₀ hcoef
    calc
      ((Ej / 2 : ℝ) : ℂ) * (ψ 1 + ψ 3) =
          (((energiaDiagonal Ec ng n 2 : ℝ) : ℂ) - z) * ψ 2 :=
        hψ.symm
      _ =
          (((energiaDiagonal Ec ng n 2 : ℝ) : ℂ) - z) * φ 2 := by
        rw [hψ2]
      _ =
          ((Ej / 2 : ℝ) : ℂ) * (φ 1 + φ 3) :=
        hφ
  have hsum' : ψ 1 + ψ 3 = ψ 1 + φ 3 := by
    rw [← hψ1] at hsum
    exact hsum
  exact add_left_cancel hsum'

-- Unicitat de l'autovector a partir de la primera component.
theorem eigenvector_equal_of_first_component
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = φ 0) :
    ψ = φ := by
  have hψ1 :
      ψ 1 = φ 1 :=
    eigenvector_component_one_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  have hψ2 :
      ψ 2 = φ 2 :=
    eigenvector_component_two_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  have hψ3 :
      ψ 3 = φ 3 :=
    eigenvector_component_three_determined
      Ec Ej ng n z ψ φ hEj hψeig hφeig hψ0
  funext k
  fin_cases k
  · exact hψ0
  · exact hψ1
  · exact hψ2
  · exact hψ3

-- Unicitat de l'autovector normalitzat:
-- si la primera component val 1, l'autovector és únic.
theorem eigenvector_normalized_unique_from_components
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ)
    (hψ0 : ψ 0 = 1)
    (hφ0 : φ 0 = 1) :
    ψ = φ := by
  apply eigenvector_equal_of_first_component
    Ec Ej ng n z ψ φ hEj hψeig hφeig
  rw [hψ0, hφ0]

-- Tot autovector no nul admet un únic representant
-- normalitzat amb primera component igual a 1.
theorem eigenvector_normalized_exists_unique
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    ∃! φ : Estat4,
      Hamiltonia4 Ec Ej ng n φ = z • φ ∧
      φ 0 = 1 := by
  obtain ⟨φ, hφeig, hφ0⟩ :=
    eigenvector_normalitzable
      Ec Ej ng n z ψ hEj hψ heigen
  refine ⟨φ, ⟨hφeig, hφ0⟩, ?_⟩
  intro χ hχ
  exact (eigenvector_normalized_unique
    Ec Ej ng n z φ χ hEj
    hφeig hχ.1 hφ0 hχ.2).symm

-- Cada zero admissible de la fracció contínua
-- determina un únic autovector normalitzat.
theorem fraccioContinua4_autovector_normalitzat_unic_2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hF :
      fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0) :
    ∃! ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  obtain ⟨ψ, hψeig, hψ0⟩ :=
    fraccioContinua4_implica_autovector_normalitzat
      Ec Ej ng n z hEj hD1 hD2 hD3 hF
  refine ⟨ψ, ⟨hψeig, hψ0⟩, ?_⟩
  intro φ hφ
  exact (eigenvector_normalized_unique_from_components
    Ec Ej ng n z ψ φ hEj
    hψeig hφ.1 hψ0 hφ.2).symm

-- La fracció contínua s'anul·la
-- si i només si existeix un autovector normalitzat.
theorem fraccioContinua4_iff_autovector_normalitzat
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0 ↔
      ∃ ψ : Estat4,
        Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
        ψ 0 = 1 := by
  constructor
  · intro hF
    exact fraccioContinua4_implica_autovector_normalitzat
      Ec Ej ng n z hEj hD1 hD2 hD3 hF
  · rintro ⟨ψ, hψeig, hψ0⟩
    exact
      (fraccioContinua4_eq_zero_iff_esAutovalor
        Ec Ej ng n z hD1 hD2 hD3).2
        ⟨ψ, by
          intro hzero
          have hval := congrFun hzero 0
          rw [hψ0] at hval
          exact one_ne_zero hval,
         hψeig⟩

-- La fracció contínua s'anul·la
-- si i només si existeix un únic autovector normalitzat.
theorem fraccioContinua4_iff_autovector_normalitzat_unic
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    fraccioContinua4
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z = 0 ↔
      ∃! ψ : Estat4,
        Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
        ψ 0 = 1 := by
  constructor
  · intro hF
    exact
      fraccioContinua4_autovector_normalitzat_unic_2
        Ec Ej ng n z hEj hD1 hD2 hD3 hF
  · intro hUnique
    obtain ⟨ψ, hψ⟩ := hUnique
    exact
      (fraccioContinua4_iff_autovector_normalitzat
        Ec Ej ng n z hEj hD1 hD2 hD3).2
        ⟨ψ, hψ.1⟩

-- Cada arrel del polinomi característic determina
-- un únic autovector normalitzat.
theorem polinomiTransmon4_arrel_implica_autovector_normalitzat_unic
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hz :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0) :
    ∃! ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  apply
    fraccioContinua4_iff_autovector_normalitzat_unic
      Ec Ej ng n z hEj hD1 hD2 hD3 |>.mp
  exact
    (polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
      Ec Ej ng n z hD1 hD2 hD3).mp hz

-- Les arrels del polinomi característic
-- corresponen exactament als autovectors normalitzats únics.
theorem polinomiTransmon4_iff_autovector_normalitzat_unic
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (hD1 :
      D1
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD2 :
      D2
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0)
    (hD3 :
      D3
        (diagonalComplex Ec ng n 0)
        (diagonalComplex Ec ng n 1)
        (diagonalComplex Ec ng n 2)
        (diagonalComplex Ec ng n 3)
        (acoblament Ej) z ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).eval z = 0 ↔
      ∃! ψ : Estat4,
        Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
        ψ 0 = 1 := by
  constructor
  · intro hz
    exact
      polinomiTransmon4_arrel_implica_autovector_normalitzat_unic
        Ec Ej ng n z hEj hD1 hD2 hD3 hz
  · intro hUnique
    obtain ⟨ψ, hψ⟩ := hUnique
    apply
      (polinomiTransmon4_eval_eq_zero_iff_fraccioContinua4_eq_zero
        Ec Ej ng n z hD1 hD2 hD3).mpr
    exact
      (fraccioContinua4_iff_autovector_normalitzat
        Ec Ej ng n z hEj hD1 hD2 hD3).mpr
        ⟨ψ, hψ.1⟩

-- Caracterització espectral completa sense hipòtesis
-- sobre els pivots de la fracció contínua.
-- Caracterització espectral completa sense hipòtesis
-- sobre els pivots de la fracció contínua.
theorem P4_iff_autovector_normalitzat_unic_sense_pivots
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0) :
    (P4
      (diagonalComplex Ec ng n 0)
      (diagonalComplex Ec ng n 1)
      (diagonalComplex Ec ng n 2)
      (diagonalComplex Ec ng n 3)
      (acoblament Ej)).eval z = 0 ↔
    ∃! ψ : Estat4,
      Hamiltonia4 Ec Ej ng n ψ = z • ψ ∧
      ψ 0 = 1 := by
  constructor
  · intro hz
    obtain ⟨ψ, hψeig, hψ0⟩ :=
      arrelP4_implica_autovector_normalitzat
        Ec Ej ng n z hEj hz
    refine ⟨ψ, ⟨hψeig, hψ0⟩, ?_⟩
    intro φ hφ
    exact (eigenvector_normalized_unique
      Ec Ej ng n z ψ φ hEj
      hψeig hφ.1 hψ0 hφ.2).symm
  · intro hUnique
    obtain ⟨ψ, hψ⟩ := hUnique
    apply
      (autovalor_iff_arrelP4 Ec Ej ng n z).mp
    refine ⟨ψ, ?_, hψ.1.1⟩
    · intro hzero
      have hval := congrFun hzero 0
      rw [hψ.1.2] at hval
      exact one_ne_zero hval

-- Tot autovector no nul determina un únic
-- representant normalitzat amb primera component igual a 1.
theorem eigenvector_normalized_exists_unique_general
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    ∃! φ : Estat4,
      Hamiltonia4 Ec Ej ng n φ = z • φ ∧
      φ 0 = 1 := by
  exact
    eigenvector_normalized_exists_unique
      Ec Ej ng n z ψ hEj hψ heigen

-- Dos autovectors associats al mateix autovalor
-- no poden ser linealment independents.
theorem eigenvectors_same_eigenvalue_not_independent
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ φ : Estat4)
    (hEj : Ej ≠ 0)
    (hψ : ψ ≠ 0)
    (_hφ : φ ≠ 0)
    (hψeig :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ)
    (hφeig :
      Hamiltonia4 Ec Ej ng n φ = z • φ) :
    ¬ LinearIndependent ℂ ![ψ, φ] := by
  intro hLI
  obtain ⟨c, hc⟩ :=
    eigenvectors_proportional
      Ec Ej ng n z ψ φ hEj hψ hψeig hφeig
  have hrel :
      φ = c • ψ := hc
  have hzero :
      (-(c)) • ![ψ, φ] 0 +
          (1 : ℂ) • ![ψ, φ] 1 = 0 := by
    simp [hrel]
  have h :
      ∀ (g : Fin 2 → ℂ),
        ∑ i, g i • ![ψ, φ] i = 0 →
        ∀ i, g i = 0 :=
    Fintype.linearIndependent_iff.mp hLI
  have h' :
      ∑ i : Fin 2, (![(-(c)), (1 : ℂ)] i) • ![ψ, φ] i = 0 := by
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero]
    simp [hrel]
  have h'' := h (![(-(c)), (1 : ℂ)]) h'
  have hsecond := h'' 1
  norm_num at hsecond

-- Tot espai propi no trivial està generat per qualsevol
-- dels seus vectors no nuls.
theorem espaiPropi_eq_span_singleton
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (ψ : Estat4)
    (hψ : ψ ∈ espaiPropi Ec Ej ng n z)
    (hψne : ψ ≠ 0) :
    espaiPropi Ec Ej ng n z =
      Submodule.span ℂ ({ψ} : Set Estat4) := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨c, hc⟩ :=
      espaiPropi_generat_per_un_vector
        Ec Ej ng n z hEj ψ hψ hψne φ hφ
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro φ hφ
    simp only [Set.mem_singleton_iff] at hφ
    rw [hφ]
    exact hψ

-- Dos vectors no nuls d'un mateix espai propi
-- són necessàriament proporcionals.
theorem espaiPropi_vectors_proporcionals
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (ψ φ : Estat4)
    (hψ : ψ ∈ espaiPropi Ec Ej ng n z)
    (hφ : φ ∈ espaiPropi Ec Ej ng n z)
    (hψne : ψ ≠ 0) :
    ∃ c : ℂ, φ = c • ψ := by
  exact
    espaiPropi_generat_per_un_vector
      Ec Ej ng n z hEj ψ hψ hψne φ hφ

-- La representació d'un vector de l'espai propi
-- com a múltiple d'un autovector no nul és única.
theorem espaiPropi_coefficient_unique
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hEj : Ej ≠ 0)
    (ψ φ : Estat4)
    (hψ : ψ ∈ espaiPropi Ec Ej ng n z)
    (hφ : φ ∈ espaiPropi Ec Ej ng n z)
    (hψne : ψ ≠ 0) :
    ∃! c : ℂ, φ = c • ψ := by
  obtain ⟨c, hc⟩ :=
    espaiPropi_generat_per_un_vector
      Ec Ej ng n z hEj ψ hψ hψne φ hφ
  refine ⟨c, hc, ?_⟩
  intro d hd
  have hψ0 :
      ψ 0 ≠ 0 :=
    eigenvector_first_ne_zero
      Ec Ej ng n z ψ hEj hψne
      ((mem_espaiPropi_iff Ec Ej ng n z ψ).mp hψ)
  have hcoord := congrFun hc 0
  have hcoord' := congrFun hd 0
  simp only [Pi.smul_apply, smul_eq_mul] at hcoord hcoord'
  rw [hcoord] at hcoord'
  exact (mul_right_cancel₀ hψ0 hcoord').symm

-- El polinomi característic del transmon és separable
-- quan el terme d'acoblament és no nul.
noncomputable def matriuHamiltonia4
    (Ec Ej ng : ℝ) (n : ℤ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix'
    (Hamiltonia4 Ec Ej ng n)

-- El polinomi característic del transmon és separable
-- quan el terme d'acoblament és no nul.
theorem matriuHamiltonia4_hermitian
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (matriuHamiltonia4 Ec Ej ng n).IsHermitian := by
  rw [Matrix.IsHermitian]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply,
    matriuHamiltonia4,
    LinearMap.toMatrix'_apply,
    Hamiltonia4]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.conj_ofReal]

-- Les entrades d'una matriu hermítica satisfan
-- Aᵢⱼ = conj(Aⱼᵢ).
theorem matriuHamiltonia4_entry_conj
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i j : Fin 4) :
    (matriuHamiltonia4 Ec Ej ng n) i j =
      star ((matriuHamiltonia4 Ec Ej ng n) j i) := by
  have h :=
    matriuHamiltonia4_hermitian Ec Ej ng n
  have hij := congrFun (congrFun h i) j
  simpa only [Matrix.conjTranspose_apply] using hij.symm

-- Els elements diagonals de la matriu Hamiltoniana
-- tenen part imaginària nul·la.
theorem matriuHamiltonia4_diagonal_im
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i : Fin 4) :
    ((matriuHamiltonia4 Ec Ej ng n) i i).im = 0 := by
  have h := matriuHamiltonia4_entry_conj Ec Ej ng n i i
  have him := congrArg Complex.im h
  simp at him
  linarith

-- Els elements diagonals de la matriu Hamiltoniana
-- són exactament les energies diagonals del model.
theorem matriuHamiltonia4_diagonal_eq
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i : Fin 4) :
    (matriuHamiltonia4 Ec Ej ng n) i i =
      (energiaDiagonal Ec ng n i : ℂ) := by
  simp only [matriuHamiltonia4, LinearMap.toMatrix'_apply]
  simp only [Hamiltonia4, Pi.single]
  fin_cases i <;>
    norm_num [Pi.single, Function.update, Hamiltonia4]

-- Totes les entrades de la matriu Hamiltoniana
-- tenen part imaginària nul·la.
theorem matriuHamiltonia4_entry_im
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (i j : Fin 4) :
    ((matriuHamiltonia4 Ec Ej ng n) i j).im = 0 := by
  simp only [matriuHamiltonia4, LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Hamiltonia4, Complex.ofReal_im]

-- La matriu Hamiltoniana és simètrica.
theorem matriuHamiltonia4_symmetric
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (matriuHamiltonia4 Ec Ej ng n).IsSymm := by
  rw [Matrix.IsSymm]
  apply Matrix.ext
  intro i j
  have h := matriuHamiltonia4_entry_conj Ec Ej ng n i j
  have hjm := matriuHamiltonia4_entry_im Ec Ej ng n j i
  have hreal :
      star (matriuHamiltonia4 Ec Ej ng n j i) =
        matriuHamiltonia4 Ec Ej ng n j i := by
    exact Complex.conj_eq_iff_im.mpr hjm
  change matriuHamiltonia4 Ec Ej ng n j i =
    matriuHamiltonia4 Ec Ej ng n i j
  calc
    matriuHamiltonia4 Ec Ej ng n j i =
        star (matriuHamiltonia4 Ec Ej ng n j i) := hreal.symm
    _ = matriuHamiltonia4 Ec Ej ng n i j := h.symm

-- Tot vector propi de l'operador és vector propi de la
-- representació matricial explícita.
theorem eigenvector_implica_matrix_eigenvector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      Hamiltonia4 Ec Ej ng n ψ = z • ψ) :
    (fun i => ∑ j : Fin 4,
      Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
        z • ψ := by
  rw [← Hamiltonia4_eq_matrix Ec Ej ng n ψ]
  exact heigen

-- Tot vector propi de la representació matricial explícita
-- és vector propi de l'operador Hamiltonia4.
theorem matrix_eigenvector_implica_eigenvector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4)
    (heigen :
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
          z • ψ) :
    Hamiltonia4 Ec Ej ng n ψ = z • ψ := by
  rw [Hamiltonia4_eq_matrix]
  exact heigen

-- Equivalència entre les representacions operatorial i matricial
-- de l'equació de valors propis del transmon.
theorem eigenvector_iff_matrix_eigenvector
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (ψ : Estat4) :
    Hamiltonia4 Ec Ej ng n ψ = z • ψ ↔
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
          z • ψ := by
  constructor
  · intro h
    exact eigenvector_implica_matrix_eigenvector
      Ec Ej ng n z ψ h
  · intro h
    exact matrix_eigenvector_implica_eigenvector
      Ec Ej ng n z ψ h

-- Tot autovalor de l'operador Hamiltonià és autovalor
-- de la matriu explícita.
theorem eigenvalue_implica_matrix_eigenvalue
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz : EsAutovalor Ec Ej ng n z) :
    ∃ ψ : Estat4, ψ ≠ 0 ∧
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
          z • ψ := by
  obtain ⟨ψ, hψ, heigen⟩ := hz
  refine ⟨ψ, hψ, ?_⟩
  exact
    (eigenvector_iff_matrix_eigenvector
      Ec Ej ng n z ψ).mp heigen

-- Tot autovalor de la matriu explícita és autovalor
-- de l'operador Hamiltonià.
theorem matrix_eigenvalue_implica_eigenvalue
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hmat :
      ∃ ψ : Estat4, ψ ≠ 0 ∧
        (fun i => ∑ j : Fin 4,
          Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
            z • ψ) :
    EsAutovalor Ec Ej ng n z := by
  obtain ⟨ψ, hψ, heigen⟩ := hmat
  refine ⟨ψ, hψ, ?_⟩
  exact
    (eigenvector_iff_matrix_eigenvector
      Ec Ej ng n z ψ).mpr heigen

-- Equivalència entre els autovalors de l'operador
-- Hamiltonià i els de la seua representació matricial.
theorem eigenvalue_iff_matrix_eigenvalue
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ) :
    EsAutovalor Ec Ej ng n z ↔
      ∃ ψ : Estat4, ψ ≠ 0 ∧
        (fun i => ∑ j : Fin 4,
          Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
            z • ψ := by
  constructor
  · exact eigenvalue_implica_matrix_eigenvalue
      Ec Ej ng n z
  · exact matrix_eigenvalue_implica_eigenvalue
      Ec Ej ng n z

-- Tots els autovalors del Hamiltonià de quatre nivells
-- són nombres reals.
theorem autovalor_transmon4_es_real
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hz : EsAutovalor Ec Ej ng n z) :
    z.im = 0 := by
  have harrel :=
    (autovalor_iff_arrelP4 Ec Ej ng n z).mp hz
  exact P4_arrel_es_real Ec Ej ng n z harrel

-- Tots els valors propis de la matriu explícita
-- del Hamiltonià de quatre nivells són reals.
theorem matrix_eigenvalue_es_real
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : ℂ)
    (hmat :
      ∃ ψ : Estat4, ψ ≠ 0 ∧
        (fun i => ∑ j : Fin 4,
          Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
            z • ψ) :
    z.im = 0 := by
  apply autovalor_transmon4_es_real Ec Ej ng n z
  exact
    matrix_eigenvalue_implica_eigenvalue
      Ec Ej ng n z hmat

-- Els vectors propis de la matriu explícita associats
-- a autovalors diferents són ortogonals.
theorem matrix_eigenvectors_orthogonal_of_distinct
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z w : ℂ)
    (ψ φ : Estat4)
    (hψ : ψ ≠ 0)
    (_hφ : φ ≠ 0)
    (hzw : z ≠ w)
    (hψeig :
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
          z • ψ)
    (hφeig :
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * φ j) =
          w • φ) :
    producteIntern4 ψ φ = 0 := by
  have hz :=
    matrix_eigenvalue_es_real Ec Ej ng n z
      ⟨ψ, hψ, hψeig⟩
  exact
    eigenvectors_orthogonal_of_distinct
      Ec Ej ng n z w ψ φ hz hzw
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n z ψ hψeig)
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n w φ hφeig)

-- Dos autovectors no nuls de la matriu explícita
-- associats a autovalors diferents són vectors diferents.
theorem matrix_eigenvectors_distinct
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z w : ℂ)
    (ψ φ : Estat4)
    (hψ : ψ ≠ 0)
    (hφ : φ ≠ 0)
    (hzw : z ≠ w)
    (hψeig :
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * ψ j) =
          z • ψ)
    (hφeig :
      (fun i => ∑ j : Fin 4,
        Hamiltonia4Matrix Ec Ej ng n i j * φ j) =
          w • φ) :
    ψ ≠ φ := by
  have hz :=
    matrix_eigenvalue_es_real Ec Ej ng n z
      ⟨ψ, hψ, hψeig⟩
  exact
    eigenvectors_distinct
      Ec Ej ng n z w ψ φ
      hψ hφ hz hzw
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n z ψ hψeig)
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n w φ hφeig)

-- Ortonormalitat d'una família d'autovectors
-- de la matriu explícita del transmon.
theorem familia_autovectors_matriu_ortonormal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (z : Fin 4 → ℂ)
    (ψ : Fin 4 → Estat4)
    (hψ : ∀ i, ψ i ≠ 0)
    (hinj : Function.Injective z)
    (heigen :
      ∀ i,
        (fun k => ∑ j : Fin 4,
          Hamiltonia4Matrix Ec Ej ng n k j * ψ i j) =
            z i • ψ i) :
    ∀ i j,
      producteIntern4
        (estatNormalitzat4 (ψ i) (hψ i))
        (estatNormalitzat4 (ψ j) (hψ j)) =
          if i = j then 1 else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only
    exact estatNormalitzat4_norma_unitaria
      (ψ i) (hψ i)
  · have hzw : z i ≠ z j := by
      intro heq
      apply hij
      exact hinj heq
    have hz :=
      matrix_eigenvalue_es_real Ec Ej ng n (z i)
        ⟨ψ i, hψ i, heigen i⟩
    rw [ite_eq_right hij]
    exact estatNormalitzat4_ortogonals
      Ec Ej ng n (z i) (z j)
      (ψ i) (ψ j)
      (hψ i) (hψ j)
      hz hzw
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n (z i) (ψ i) (heigen i))
      (matrix_eigenvector_implica_eigenvector
        Ec Ej ng n (z j) (ψ j) (heigen j))

-- Tota arrel del polinomi característic
-- és un dels quatre autovalors espectrals.
theorem arrelTransmon4_eq_autovalorEspectral
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0)
    (z : ℂ)
    (hz :
      (polinomiTransmon4 Ec Ej ng n).eval z = 0) :
    ∃ j : Fin 4,
      z = autovalorsEspectrals4 Ec Ej ng n j := by
  rw [polinomiTransmon4_eval_eq_prod_autovalors
    Ec Ej ng n hEj z] at hz
  have hzero :
      ∃ j : Fin 4,
        z - autovalorsEspectrals4 Ec Ej ng n j = 0 := by
    by_contra h
    push Not at h
    have hne :
        ∀ j : Fin 4,
          z - autovalorsEspectrals4 Ec Ej ng n j ≠ 0 :=
      h
    have hprod :
        ∏ j : Fin 4,
          (z - autovalorsEspectrals4 Ec Ej ng n j) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact hne j
    exact hprod hz
  obtain ⟨j, hj⟩ := hzero
  exact ⟨j, sub_eq_zero.mp hj⟩

  -- Un nombre complex és arrel del polinomi característic
-- si i només si és un dels quatre autovalors espectrals.
theorem autovalorEspectral4_és_arrel_iff
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0)
    (z : ℂ) :
    (polinomiTransmon4 Ec Ej ng n).eval z = 0 ↔
      ∃ j : Fin 4,
        z = autovalorsEspectrals4 Ec Ej ng n j := by
  constructor
  · exact
      arrelTransmon4_eq_autovalorEspectral
        Ec Ej ng n hEj z
  · rintro ⟨j, rfl⟩
    exact autovalorEspectral4_es_arrel
      Ec Ej ng n j

-- Els quatre autovalors espectrals del transmon
-- són diferents dos a dos quan Ej és no nul.
theorem autovalorsEspectrals4_distints
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0)
    (i j : Fin 4)
    (hij : i ≠ j) :
    autovalorsEspectrals4 Ec Ej ng n i ≠
      autovalorsEspectrals4 Ec Ej ng n j := by
  intro heq
  have hinj :=
    autovalorsEspectrals4_injective
      Ec Ej ng n hEj
  exact hij (hinj heq)

-- El polinomi característic del transmon és separable
-- quan el terme d'acoblament és no nul.
theorem coprime_X_sub_C
    (a b : ℂ)
    (hab : a ≠ b) :
    IsCoprime
      (Polynomial.X - Polynomial.C a)
      (Polynomial.X - Polynomial.C b) := by
  let c : ℂ := (b - a)⁻¹
  have hc : c * (b - a) = 1 := by
    dsimp [c]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm)
  refine ⟨Polynomial.C c, -Polynomial.C c, ?_⟩
  have h :
      Polynomial.C c * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C c * (Polynomial.X - Polynomial.C b) =
        Polynomial.C (c * (b - a)) := by
    calc
      _ = Polynomial.C c * Polynomial.X -
          Polynomial.C (c * a) -
          (Polynomial.C c * Polynomial.X -
            Polynomial.C (c * b)) := by
              simp only [mul_sub, neg_mul, Polynomial.C_mul]
              abel
      _ = Polynomial.C (-(c * a) + c * b) := by
        simp only [Polynomial.C_add, Polynomial.C_neg]
        ring
      _ = Polynomial.C (c * (b - a)) := by
        congr 1
        ring
  rw [h, hc]
  simp

theorem polinomiTransmon4_separable
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hEj : Ej ≠ 0) :
    (polinomiTransmon4 Ec Ej ng n).Separable := by
  rw [polinomiTransmon4_eq_prod_autovalors_fin
    Ec Ej ng n hEj]
  apply Polynomial.separable_prod
  · intro i j hij
    apply coprime_X_sub_C--factors_X_sub_C_coprime
    intro heq
    apply hij
    exact autovalorsEspectrals4_injective
      Ec Ej ng n hEj heq
  · intro i
    exact Polynomial.separable_X_sub_C

-- EN PROGRÉS / EN PROGRESO / IN PROGRESS

end Espectre_Transmon
