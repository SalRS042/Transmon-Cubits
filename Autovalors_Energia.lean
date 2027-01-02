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

-- Primer coeficient de la fracció continuada.
noncomputable def r1Transmon
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  -Ej ^ 2 /
    (4 * Ec * (n + 3 - ng) ^ 2)

-- Segon coeficient de la fracció continuada.
noncomputable def r2Transmon
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  -Ej ^ 2 /
    (4 * Ec * (n + 2 - ng) ^ 2 -
      r1Transmon Ec Ej ng n)

-- Tercer coeficient de la fracció continuada.
noncomputable def r3Transmon
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  -Ej ^ 2 /
    (4 * Ec * (n + 1 - ng) ^ 2 -
      r2Transmon Ec Ej ng n)

-- El denominador de r1 no és nul si Ec ≠ 0
-- i n + 3 - ng ≠ 0.
theorem denominador_r1_ne_zero
    (Ec ng : ℝ)
    (n : ℤ)
    (hEc : Ec ≠ 0)
    (hshift : (n : ℝ) + 3 - ng ≠ 0) :
    4 * Ec * ((n : ℝ) + 3 - ng) ^ 2 ≠ 0 := by
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) hEc)
    (pow_ne_zero 2 hshift)

-- El denominador de r2 no és nul.
theorem denominador_r2_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden :
      4 * Ec * ((n : ℝ) + 2 - ng) ^ 2 -
        r1Transmon Ec Ej ng n ≠ 0) :
    4 * Ec * ((n : ℝ) + 2 - ng) ^ 2 -
      r1Transmon Ec Ej ng n ≠ 0 := by
  exact hden

-- El denominador de r3 no és nul.
theorem denominador_r3_ne_zero
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden :
      4 * Ec * ((n : ℝ) + 1 - ng) ^ 2 -
        r2Transmon Ec Ej ng n ≠ 0) :
    4 * Ec * ((n : ℝ) + 1 - ng) ^ 2 -
      r2Transmon Ec Ej ng n ≠ 0 := by
  exact hden

-- Primera matriu de transformació per la dreta.
noncomputable def R1Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, r, 1
  ]

-- Primera matriu de transformació per l'esquerra.
noncomputable def L1Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, r;
    0, 0, 0, 1
  ]

-- El determinant de R1 és igual a 1.
lemma R1_lower (r : ℝ) :
    (R1Transmon r).IsLowerTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [R1Transmon] at *

lemma R1_diag (r : ℝ) :
    ∏ i : Fin 4, R1Transmon r i i = 1 := by
  simp [R1Transmon, Fin.prod_univ_succ]

theorem det_R1Transmon (r : ℝ) :
    (R1Transmon r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact R1_diag r
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [R1Transmon] at *

-- El determinant de L1 és igual a 1.
theorem L1_diag (r : ℝ) :
    ∏ i : Fin 4, L1Transmon r i i = 1 := by
  simp [L1Transmon, Fin.prod_univ_succ]

theorem det_L1Transmon (r : ℝ) :
    (L1Transmon r).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact L1_diag r
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [L1Transmon] at *

-- Representació real de la matriu Hamiltoniana de quatre nivells.
noncomputable def Hamiltonia4RealMatrix
    (Ec Ej ng : ℝ) (n : ℤ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if i = j then
      energiaDiagonal Ec ng n i
    else if i.val + 1 = j.val ∨
            j.val + 1 = i.val then
      -(Ej / 2)
    else
      0

-- Coeficient de la primera transformació.
noncomputable def r1Coefficient
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  (Ej / 2) / energiaDiagonal Ec ng n 3

-- La primera transformació anul·la l'acoblament
-- entre els nivells 2 i 3.
theorem r1_elimina_acoblament
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    -(Ej / 2) +
      r1Coefficient Ec Ej ng n *
        energiaDiagonal Ec ng n 3 = 0 := by
  unfold r1Coefficient
  field_simp
  <;> ring

-- L'element (3,2) de la matriu Hamiltoniana
-- correspon al terme d'acoblament -Ej/2.
theorem Hamiltonia4RealMatrix_entry_32
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Hamiltonia4RealMatrix Ec Ej ng n
      (3 : Fin 4) (2 : Fin 4) = -(Ej / 2) := by
  simp [Hamiltonia4RealMatrix]

-- L'element diagonal (3,3) de la matriu
-- Hamiltoniana és l'energia del nivell 3.
theorem Hamiltonia4RealMatrix_entry_33
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Hamiltonia4RealMatrix Ec Ej ng n
      (3 : Fin 4) (3 : Fin 4) =
        energiaDiagonal Ec ng n 3 := by
  simp [Hamiltonia4RealMatrix]

-- L'element (2,3) de la matriu Hamiltoniana
-- correspon també al terme d'acoblament -Ej/2.
theorem Hamiltonia4RealMatrix_entry_23
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Hamiltonia4RealMatrix Ec Ej ng n
      (2 : Fin 4) (3 : Fin 4) = -(Ej / 2) := by
  simp [Hamiltonia4RealMatrix]

-- La fila 3 de L1 conserva únicament
-- l'element diagonal.
theorem L1Transmon_row3
    (r : ℝ) :
    ∀ j : Fin 4,
      L1Transmon r (3 : Fin 4) j =
        if j = 3 then 1 else 0 := by
  intro j
  fin_cases j <;> norm_num [L1Transmon]

-- La columna 2 de R1 conté el coeficient r
-- en la fila 3 i zeros en les altres files.
theorem R1Transmon_col2
    (r : ℝ) :
    ∀ i : Fin 4,
      R1Transmon r i (2 : Fin 4) =
        if i = 2 then 1 else if i = 3 then r else 0 := by
  intro i
  fin_cases i <;> norm_num [R1Transmon]

-- L'entrada (3,2) del producte H * R1
-- és la suma del terme d'acoblament i r
-- multiplicat per l'energia diagonal del nivell 3.
theorem Hamiltonia4RealMatrix_mul_R1_entry_32
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    (Hamiltonia4RealMatrix Ec Ej ng n *
      R1Transmon r) (3 : Fin 4) (2 : Fin 4) =
        -(Ej / 2) +
          r * energiaDiagonal Ec ng n 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    Hamiltonia4RealMatrix, R1Transmon]
  <;> ring

-- El coeficient r1 anul·la l'entrada (3,2)
-- del producte H * R1.
theorem r1_cancella_entry_32
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    (Hamiltonia4RealMatrix Ec Ej ng n *
      R1Transmon (r1Coefficient Ec Ej ng n))
        (3 : Fin 4) (2 : Fin 4) = 0 := by
  rw [Hamiltonia4RealMatrix_mul_R1_entry_32]
  exact r1_elimina_acoblament Ec Ej ng n hden

-- L'entrada (2,3) del producte L1 * H
-- és el terme d'acoblament més r multiplicat
-- per l'energia diagonal del nivell 3.
theorem L1Transmon_mul_H_entry_23
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    (L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n)
        (2 : Fin 4) (3 : Fin 4) =
      -(Ej / 2) +
        r * energiaDiagonal Ec ng n 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, Hamiltonia4RealMatrix]

-- El coeficient r1 anul·la l'entrada (2,3)
-- del producte L1 * H.
theorem r1_cancella_entry_23
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    (L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n)
        (2 : Fin 4) (3 : Fin 4) = 0 := by
  rw [L1Transmon_mul_H_entry_23]
  exact r1_elimina_acoblament Ec Ej ng n hden

-- La columna 3 de R1 és la columna canònica.
theorem R1Transmon_col3
    (r : ℝ) :
    ∀ i : Fin 4,
      R1Transmon r i (3 : Fin 4) =
        if i = 3 then 1 else 0 := by
  intro i
  fin_cases i <;> norm_num [R1Transmon]

-- La multiplicació per R1 conserva l'entrada (2,3)
-- perquè la columna 3 de R1 és canònica.
theorem L1_H_R1_entry_23
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (2 : Fin 4) (3 : Fin 4) =
    (L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n)
        (2 : Fin 4) (3 : Fin 4) := by
  simp [Matrix.mul_apply, R1Transmon_col3]

-- La primera transformació anul·la l'acoblament
-- entre els nivells 2 i 3 en el producte complet L1 * H * R1.
theorem r1_elimina_acoblament_complet_23
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon (r1Coefficient Ec Ej ng n))
        (2 : Fin 4) (3 : Fin 4) = 0 := by
  rw [L1_H_R1_entry_23]
  rw [r1_cancella_entry_23 Ec Ej ng n hden]

-- La primera transformació anul·la l'acoblament
-- entre els nivells 3 i 2 en el producte complet L1 * H * R1.
theorem r1_elimina_acoblament_complet_32
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon (r1Coefficient Ec Ej ng n))
        (3 : Fin 4) (2 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    r1Coefficient, Matrix.vecMul, Matrix.vecHead,
    Matrix.vecTail]
  field_simp
  <;> ring

-- La primera transformació conserva l'element
-- diagonal (3,3) de la matriu Hamiltoniana.
theorem r1_conserva_diagonal_33
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (3 : Fin 4) (3 : Fin 4) =
        energiaDiagonal Ec ng n 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Correcció de l'energia diagonal del nivell 2
-- després de la primera transformació L1 * H * R1.
theorem r1_correccio_diagonal_22
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (2 : Fin 4) (2 : Fin 4) =
      energiaDiagonal Ec ng n 2
        - Ej * r
        + r ^ 2 * energiaDiagonal Ec ng n 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Correcció explícita de l'energia del nivell 2
-- després d'aplicar la primera transformació.
theorem r1_correccio_diagonal_22_explicita
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hden : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon (r1Coefficient Ec Ej ng n))
        (2 : Fin 4) (2 : Fin 4) =
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) := by
  rw [r1_correccio_diagonal_22]
  unfold r1Coefficient
  field_simp [hden]
  <;> ring

-- Coeficient de la segona transformació,
-- calculat amb l'energia corregida del nivell 2.
noncomputable def r2Coefficient
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  (Ej / 2) /
    (energiaDiagonal Ec ng n 2 -
      Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))

-- El coeficient r2 elimina l'acoblament
-- utilitzant l'energia corregida del nivell 2.
theorem r2_elimina_acoblament
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (hden :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    -(Ej / 2) +
      r2Coefficient Ec Ej ng n *
        (energiaDiagonal Ec ng n 2 -
          Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)) = 0 := by
  unfold r2Coefficient
  field_simp
  have hA :
      energiaDiagonal Ec ng n 2 * 4 *
        energiaDiagonal Ec ng n 3 - Ej ^ 2 ≠ 0 := by
    intro h
    apply hden
    field_simp [h3]
    nlinarith [h]
  rw [div_self hA]
  <;> ring

-- Segona matriu de transformació per la dreta.
noncomputable def R2Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, 0, 0, 0;
    0, 1, 0, 0;
    0, r, 1, 0;
    0, 0, 0, 1
  ]

-- Segona matriu de transformació per l'esquerra.
noncomputable def L2Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, 0, 0, 0;
    0, 1, r, 0;
    0, 0, 1, 0;
    0, 0, 0, 1
  ]

-- L'entrada (2,1) després de la segona
-- transformació depèn de les entrades (2,1)
-- i (2,2) de la matriu original.
lemma L2_M_R2_entry_21
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (2 : Fin 4) (1 : Fin 4) =
      M 2 1 + r * M 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- L'entrada (1,2) després de la segona
-- transformació depèn de les entrades (1,2)
-- i (2,2) de la matriu original.
lemma L2_M_R2_entry_12
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (1 : Fin 4) (2 : Fin 4) =
      M 1 2 + r * M 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La primera transformació conserva l'entrada
-- (2,1) de la Hamiltoniana.
theorem r1_conserva_acoblament_21
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (2 : Fin 4) (1 : Fin 4) =
        -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La segona transformació elimina l'acoblament
-- (2,1) després de la primera transformació.
theorem r2_elimina_acoblament_complet_21
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (hden :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n))) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (2 : Fin 4) (1 : Fin 4) = 0 := by
  rw [L2_M_R2_entry_21]
  rw [r1_conserva_acoblament_21]
  rw [r1_correccio_diagonal_22_explicita
    Ec Ej ng n h3]
  exact r2_elimina_acoblament Ec Ej ng n h3 hden

-- La primera transformació conserva l'acoblament (1,2).
theorem r1_conserva_acoblament_12
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (1 : Fin 4) (2 : Fin 4) =
        -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La segona transformació elimina l'acoblament
-- simètric (1,2) després de la primera transformació.
theorem r2_elimina_acoblament_complet_12
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (hden :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n))) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (2 : Fin 4) = 0 := by
  rw [L2_M_R2_entry_12]
  rw [r1_conserva_acoblament_12]
  rw [r1_correccio_diagonal_22_explicita
    Ec Ej ng n h3]
  exact r2_elimina_acoblament Ec Ej ng n h3 hden

-- L'entrada diagonal (1,1) després de la segona
-- transformació.
lemma L2_M_R2_entry_11
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (1 : Fin 4) (1 : Fin 4) =
      M 1 1 + r * M 2 1 +
        r * M 1 2 + r ^ 2 * M 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La primera transformació conserva l'energia
-- diagonal del nivell 1.
theorem r1_conserva_diagonal_11
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (1 : Fin 4) (1 : Fin 4) =
        energiaDiagonal Ec ng n 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon, Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Correcció explícita de l'energia del nivell 1
-- després de les dues primeres transformacions.
theorem r2_correccio_diagonal_11
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (hden :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n))) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (1 : Fin 4) =
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) := by
  rw [L2_M_R2_entry_11]
  rw [r1_conserva_diagonal_11]
  rw [r1_conserva_acoblament_12]
  rw [r1_conserva_acoblament_21]
  rw [r1_correccio_diagonal_22_explicita
    Ec Ej ng n h3]
  unfold r2Coefficient
  have hA :
      energiaDiagonal Ec ng n 2 * 4 *
        energiaDiagonal Ec ng n 3 - Ej ^ 2 ≠ 0 := by
    intro h
    apply hden
    field_simp [h3]
    nlinarith [h]
  field_simp [h3, hA]
  <;> ring

-- Coeficient de la tercera transformació,
-- calculat amb l'energia corregida del nivell 1.
noncomputable def r3Coefficient
    (Ec Ej ng : ℝ)
    (n : ℤ) : ℝ :=
  (Ej / 2) /
    (energiaDiagonal Ec ng n 1 -
      Ej ^ 2 /
        (4 * (energiaDiagonal Ec ng n 2 -
          Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))

-- El coeficient r3 elimina l'últim acoblament
-- utilitzant l'energia corregida del nivell 1.
theorem r3_elimina_acoblament
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 / (4 * (energiaDiagonal Ec ng n 2 -
          Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    -(Ej / 2) +
      r3Coefficient Ec Ej ng n *
        (energiaDiagonal Ec ng n 1 -
          Ej ^ 2 /
            (4 * (energiaDiagonal Ec ng n 2 -
              Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)))) = 0 := by
  unfold r3Coefficient
  have hA :
      energiaDiagonal Ec ng n 2 * 4 *
        energiaDiagonal Ec ng n 3 - Ej ^ 2 ≠ 0 := by
    intro h
    apply h2
    field_simp [h3]
    nlinarith [h]
  have hB :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 * energiaDiagonal Ec ng n 3 /
          (4 * energiaDiagonal Ec ng n 2 *
            energiaDiagonal Ec ng n 3 - Ej ^ 2) ≠ 0 := by
    intro h
    apply h1
    rw [show
      Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) =
        Ej ^ 2 * energiaDiagonal Ec ng n 3 /
          (4 * energiaDiagonal Ec ng n 2 *
            energiaDiagonal Ec ng n 3 - Ej ^ 2) by
      field_simp [h3, hA]
      <;> ring]
    exact h
  field_simp [h3, hA, hB]
  <;> ring

-- Tercera matriu de transformació per la dreta.
noncomputable def R3Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, 0, 0, 0;
    r, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1
  ]

-- Tercera matriu de transformació per l'esquerra.
noncomputable def L3Transmon
    (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    1, r, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1
  ]

lemma R3Transmon_col0 (r : ℝ) :
    ∀ i : Fin 4,
      R3Transmon r i (0 : Fin 4) =
        if i = 0 then 1 else if i = 1 then r else 0 := by
  intro i
  fin_cases i <;> norm_num [R3Transmon]

lemma L3Transmon_row1 (r : ℝ) :
    ∀ j : Fin 4,
      L3Transmon r (1 : Fin 4) j =
        if j = 1 then 1 else 0 := by
  intro j
  fin_cases j <;> norm_num [L3Transmon]

-- L'entrada (1,0) després de la tercera
-- transformació depèn de les entrades (1,0)
-- i (1,1) de la matriu original.
lemma L3_M_R3_entry_10
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (1 : Fin 4) (0 : Fin 4) =
      M 1 0 + r * M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Les dues primeres transformacions conserven
-- l'acoblament entre els nivells 0 i 1.
theorem r12_conserva_acoblament_10
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ((L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n))) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (0 : Fin 4) = -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La tercera transformació elimina l'acoblament
-- (1,0) després de les dues transformacions anteriors.
theorem r3_elimina_acoblament_complet_10
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (1 : Fin 4) (0 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_10]
  rw [r12_conserva_acoblament_10]
  rw [r2_correccio_diagonal_11
    Ec Ej ng n h3 h2]
  exact r3_elimina_acoblament Ec Ej ng n h3 h2 h1

-- L'entrada (0,1) després de la tercera
-- transformació depèn de les entrades (0,1)
-- i (1,1) de la matriu original.
lemma L3_M_R3_entry_01
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (0 : Fin 4) (1 : Fin 4) =
      M 0 1 + r * M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Les dues primeres transformacions conserven
-- l'acoblament entre els nivells 0 i 1.
theorem r12_conserva_acoblament_01
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    ((L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n))) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (0 : Fin 4) (1 : Fin 4) = -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La tercera transformació elimina l'acoblament
-- (0,1) després de les dues transformacions anteriors.
theorem r3_elimina_acoblament_complet_01
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (0 : Fin 4) (1 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_01]
  rw [r12_conserva_acoblament_01]
  rw [r2_correccio_diagonal_11
    Ec Ej ng n h3 h2]
  exact r3_elimina_acoblament Ec Ej ng n h3 h2 h1

lemma L3_M_R3_entry_02
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (0 : Fin 4) (2 : Fin 4) =
      M 0 2 + r * M 1 2 := by
  simp only [Matrix.mul_apply]
  have hcol : ∀ i : Fin 4,
      R3Transmon r i (2 : Fin 4) =
        if i = 2 then 1 else 0 := by
    intro i
    fin_cases i <;> norm_num [R3Transmon]
  have hrow : ∀ j : Fin 4,
      L3Transmon r (0 : Fin 4) j =
        if j = 0 then 1 else if j = 1 then r else 0 := by
    intro j
    fin_cases j <;> norm_num [L3Transmon]
  simp_rw [hcol, hrow]
  simp [Fin.sum_univ_succ]

lemma transformacio_conserva_zero_02_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (0 : Fin 4) (2 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    r1Coefficient, r2Coefficient,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- L'acoblament entre els nivells 1 i 2 desapareix
-- després de les transformacions L1, R1, L2 i R2.
lemma transformacio_conserva_zero_12_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (2 : Fin 4) = 0 := by
  rw [L2_M_R2_entry_12]
  rw [r1_conserva_acoblament_12]
  rw [r1_correccio_diagonal_22_explicita
    Ec Ej ng n h3]
  unfold r2Coefficient
  have hden :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0 := h2
  calc
    -(Ej / 2) +
        (Ej / 2) /
          (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)) *
          (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)) = 0 := by
      rw [div_mul_cancel₀ (Ej / 2) hden]
      ring

-- Les tres transformacions no creen un acoblament
-- entre els nivells 0 i 2.
theorem transformacio_conserva_zero_02
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (0 : Fin 4) (2 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_02]
  rw [transformacio_conserva_zero_02_despres_R2]
  rw [transformacio_conserva_zero_12_despres_R2
    Ec Ej ng n h3 h2]
  ring

-- L'entrada (2,0) després de la tercera
-- transformació depèn de les entrades (2,0)
-- i (2,1) de la matriu original.
lemma L3_M_R3_entry_20
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (2 : Fin 4) (0 : Fin 4) =
      M 2 0 + r * M 2 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma transformacio_conserva_zero_20_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (2 : Fin 4) (0 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    r1Coefficient, r2Coefficient,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma transformacio_conserva_zero_21_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (2 : Fin 4) (1 : Fin 4) = 0 := by
  exact r2_elimina_acoblament_complet_21
    Ec Ej ng n h3 h2

-- Les tres transformacions no creen un acoblament
-- entre els nivells 2 i 0.
theorem transformacio_conserva_zero_20
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (2 : Fin 4) (0 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_20]
  rw [transformacio_conserva_zero_20_despres_R2
    Ec Ej ng n]
  rw [transformacio_conserva_zero_21_despres_R2
    Ec Ej ng n h3 h2]
  ring

-- L'entrada (0,3) continua sent zero després de la segona transformació.
lemma transformacio_conserva_zero_03_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (0 : Fin 4) (3 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    r1Coefficient, r2Coefficient,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- L'entrada (3,0) continua sent zero després de la segona transformació.
lemma transformacio_conserva_zero_30_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (3 : Fin 4) (0 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    r1Coefficient, r2Coefficient,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L3_M_R3_entry_03
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (0 : Fin 4) (3 : Fin 4) =
      M 0 3 + r * M 1 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L3_M_R3_entry_30
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (3 : Fin 4) (0 : Fin 4) =
      M 3 0 + r * M 3 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L2_M_R2_entry_31
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (3 : Fin 4) (1 : Fin 4) =
      M 3 1 + r * M 3 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- L'entrada (1,3) continua sent zero
-- després de les dues primeres transformacions.
lemma transformacio_conserva_zero_13_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (3 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  · exact Or.inr (r1_elimina_acoblament Ec Ej ng n h3)

-- L'entrada (3,1) continua sent zero
-- després de les dues primeres transformacions.
lemma transformacio_conserva_zero_31_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (3 : Fin 4) (1 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  · exact Or.inl (by
      rw [mul_comm]
      exact r1_elimina_acoblament Ec Ej ng n h3)

-- Les tres transformacions no creen un acoblament
-- entre els nivells 0 i 3.
theorem transformacio_conserva_zero_03
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (0 : Fin 4) (3 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_03]
  rw [transformacio_conserva_zero_03_despres_R2]
  rw [transformacio_conserva_zero_13_despres_R2
    Ec Ej ng n h3]
  ring

theorem transformacio_conserva_zero_30
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (3 : Fin 4) (0 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_30]
  rw [transformacio_conserva_zero_30_despres_R2]
  rw [transformacio_conserva_zero_31_despres_R2
    Ec Ej ng n h3]
  ring

-- La tercera transformació conserva el zero
-- de l'acoblament entre els nivells 1 i 2.
lemma L3_M_R3_entry_12
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (1 : Fin 4) (2 : Fin 4) =
      M 1 2 := by
  simp only [Matrix.mul_apply]
  simp [L3Transmon, R3Transmon,
    Fin.sum_univ_succ]

theorem transformacio_conserva_zero_12
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (1 : Fin 4) (2 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_12]
  rw [transformacio_conserva_zero_12_despres_R2
    Ec Ej ng n h3 h2]

lemma L3_M_R3_entry_21
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (2 : Fin 4) (1 : Fin 4) =
      M 2 1 := by
  simp only [Matrix.mul_apply]
  simp [L3Transmon, R3Transmon,
    Fin.sum_univ_succ]

theorem transformacio_conserva_zero_21
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (2 : Fin 4) (1 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_21]
  exact transformacio_conserva_zero_21_despres_R2
    Ec Ej ng n h3 h2

lemma L3_conserva_entrada_12
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 1 2 = M 1 2 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

lemma L3_conserva_entrada_21
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 2 1 = M 2 1 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

lemma L3_row3
    (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ j : Fin 4, (L3Transmon r * M) 3 j = M 3 j := by
  intro j
  rw [Matrix.mul_apply]
  simp only [L3Transmon, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ]
  norm_num

lemma R3_col3
    (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ i : Fin 4, (M * R3Transmon r) i 3 = M i 3 := by
  intro i
  rw [Matrix.mul_apply]
  simp only [R3Transmon, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ]
  norm_num

lemma L3_M_R3_entry_31
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 3 1 = M 3 1 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

lemma L3_M_R3_entry_13
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 1 3 = M 1 3 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

lemma transformacio_conserva_zero_13_despres_R3
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (1 : Fin 4) (3 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_13]
  exact transformacio_conserva_zero_13_despres_R2
    Ec Ej ng n h3

lemma transformacio_conserva_zero_31_despres_R3
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (3 : Fin 4) (1 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_31]
  exact transformacio_conserva_zero_31_despres_R2
    Ec Ej ng n h3

lemma L3_M_R3_entry_23
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 2 3 = M 2 3 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

lemma L3_M_R3_entry_32
    (M : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) :
    (L3Transmon r * M * R3Transmon r) 3 2 = M 3 2 := by
  simp only [Matrix.mul_apply, L3Transmon, R3Transmon]
  simp [Fin.sum_univ_succ]

-- L'entrada (2,3) continua sent zero
-- després de les dues primeres transformacions.
lemma transformacio_conserva_zero_23_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (2 : Fin 4) (3 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  · unfold r1Coefficient
    field_simp
    <;> ring

-- L'entrada (3,2) continua sent zero
-- després de les dues primeres transformacions.
lemma transformacio_conserva_zero_32_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (3 : Fin 4) (2 : Fin 4) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  · unfold r1Coefficient
    field_simp
    <;> ring

lemma transformacio_conserva_zero_23
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (2 : Fin 4) (3 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_23]
  exact transformacio_conserva_zero_23_despres_R2
    Ec Ej ng n h3

lemma transformacio_conserva_zero_32
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        (3 : Fin 4) (2 : Fin 4) = 0 := by
  rw [L3_M_R3_entry_32]
  exact transformacio_conserva_zero_32_despres_R2
    Ec Ej ng n h3

lemma L2_M_R2_entry_10
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ)
    (h : r * M 2 0 = 0) :
    (L2Transmon r * M * R2Transmon r) 1 0 = M 1 0 := by
  have hzero : r = 0 ∨ M 2 0 = 0 := mul_eq_zero.mp h
  simp only [Matrix.mul_apply, L2Transmon, R2Transmon]
  simp [Fin.sum_univ_succ, hzero]

lemma L1_M_R1_entry_10
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    (L1Transmon r * M * R1Transmon r) 1 0 = M 1 0 := by
  simp only [Matrix.mul_apply, L1Transmon, R1Transmon]
  simp [Fin.sum_univ_succ]

-- Definim la matriu transformada
noncomputable def Hamiltonia4Transformada
    (Ec Ej ng : ℝ)
    (n : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((L3Transmon (r3Coefficient Ec Ej ng n) *
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))) *
    R3Transmon (r3Coefficient Ec Ej ng n))

lemma Hamiltonia4Transformada_apply
    (Ec Ej ng : ℝ) (n : ℤ)
    (i j : Fin 4) :
    Hamiltonia4Transformada Ec Ej ng n i j =
      (((L3Transmon (r3Coefficient Ec Ej ng n) *
        (L2Transmon (r2Coefficient Ec Ej ng n) *
          (L1Transmon (r1Coefficient Ec Ej ng n) *
            Hamiltonia4RealMatrix Ec Ej ng n *
            R1Transmon (r1Coefficient Ec Ej ng n)) *
          R2Transmon (r2Coefficient Ec Ej ng n))) *
        R3Transmon (r3Coefficient Ec Ej ng n)) i j) := by
  rfl

theorem r1_elimina_acoblament_10
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n 1 0 = 0 := by
  rw [Hamiltonia4Transformada_apply]
  exact r3_elimina_acoblament_complet_10
    Ec Ej ng n h3 h2 h1

lemma r1_conserva_zero_20
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n *
      R1Transmon (r1Coefficient Ec Ej ng n))
        (2 : Fin 4) (0 : Fin 4) = 0 := by
  rw [Matrix.mul_apply]
  simp only [L1Transmon]
  simp only [Fin.sum_univ_succ]
  rw [Matrix.mul_apply]
  simp only [R1Transmon]
  simp only [Fin.sum_univ_succ]
  simp [Hamiltonia4RealMatrix]

-- La primera transformació conserva l'acoblament
-- entre els nivells 1 i 0.
theorem r1_conserva_acoblament_10
    (Ec Ej ng r : ℝ)
    (n : ℤ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r)
        (1 : Fin 4) (0 : Fin 4) = -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L2_M_R2_entry_10_zero
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ)
    (h : M 2 0 = 0) :
    (L2Transmon r * M * R2Transmon r) 1 0 =
      M 1 0 := by
  simp only [Matrix.mul_apply, L2Transmon, R2Transmon]
  simp only [Fin.sum_univ_succ]
  simp [h]

theorem transformacio_conserva_zero_10
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n 1 0 = 0 := by
  change
    ((L3Transmon (r3Coefficient Ec Ej ng n) *
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        (L1Transmon (r1Coefficient Ec Ej ng n) *
          Hamiltonia4RealMatrix Ec Ej ng n *
          R1Transmon (r1Coefficient Ec Ej ng n)) *
        R2Transmon (r2Coefficient Ec Ej ng n))) *
      R3Transmon (r3Coefficient Ec Ej ng n))
        1 0 = 0
  rw [L3_M_R3_entry_10]
  let M :=
    L1Transmon (r1Coefficient Ec Ej ng n) *
      Hamiltonia4RealMatrix Ec Ej ng n *
      R1Transmon (r1Coefficient Ec Ej ng n)
  have hM : M 2 0 = 0 := by
    exact r1_conserva_zero_20 Ec Ej ng n
  have hdiag :
      (L2Transmon (r2Coefficient Ec Ej ng n) *
        M * R2Transmon (r2Coefficient Ec Ej ng n))
          1 1 =
        energiaDiagonal Ec ng n 1 -
          Ej ^ 2 /
            (4 * (energiaDiagonal Ec ng n 2 -
              Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) := by
    simpa only [M] using
      r2_correccio_diagonal_11 Ec Ej ng n h3 h2
  rw [L2_M_R2_entry_10 M
    (r2Coefficient Ec Ej ng n)
    (by rw [hM]; ring)]
  rw [hdiag]
  have hentry :
      M 1 0 = -(Ej / 2) := by
    dsimp [M]
    exact r1_conserva_acoblament_10
      Ec Ej ng (r1Coefficient Ec Ej ng n) n
  rw [hentry]
  exact r3_elimina_acoblament
    Ec Ej ng n h3 h2 h1

-- Demostrem que és diagonal
theorem Hamiltonia4Transformada_es_diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    ∀ i j : Fin 4, i ≠ j →
      Hamiltonia4Transformada Ec Ej ng n i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    simp only
    try contradiction
  · exact r3_elimina_acoblament_complet_01
      Ec Ej ng n h3 h2 h1
  · exact transformacio_conserva_zero_02
      Ec Ej ng n h3 h2
  · exact transformacio_conserva_zero_03
      Ec Ej ng n h3
  · exact transformacio_conserva_zero_10
      Ec Ej ng n h3 h2 h1
  · exact transformacio_conserva_zero_12
      Ec Ej ng n h3 h2
  · exact transformacio_conserva_zero_13_despres_R3
      Ec Ej ng n h3
  · exact transformacio_conserva_zero_20
      Ec Ej ng n h3 h2
  · exact transformacio_conserva_zero_21
      Ec Ej ng n h3 h2
  · exact transformacio_conserva_zero_23
      Ec Ej ng n h3
  · exact transformacio_conserva_zero_30
      Ec Ej ng n h3
  · exact transformacio_conserva_zero_31_despres_R3
      Ec Ej ng n h3
  · exact transformacio_conserva_zero_32
      Ec Ej ng n h3

lemma L3_M_R3_entry_00
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (0 : Fin 4) (0 : Fin 4) =
      M 0 0 + r * M 0 1 +
        r * M 1 0 + r ^ 2 * M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L2_M_R2_entry_00
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (0 : Fin 4) (0 : Fin 4) =
      M 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L2_M_R2_entry_01
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (0 : Fin 4) (1 : Fin 4) =
      M 0 1 + r * M 0 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma transformacio_00_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (0 : Fin 4) (0 : Fin 4) =
      energiaDiagonal Ec ng n 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma transformacio_01_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (0 : Fin 4) (1 : Fin 4) = -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma transformacio_10_despres_R2
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (L2Transmon (r2Coefficient Ec Ej ng n) *
      (L1Transmon (r1Coefficient Ec Ej ng n) *
        Hamiltonia4RealMatrix Ec Ej ng n *
        R1Transmon (r1Coefficient Ec Ej ng n)) *
      R2Transmon (r2Coefficient Ec Ej ng n))
        (1 : Fin 4) (0 : Fin 4) = -(Ej / 2) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    L2Transmon, R2Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Calculem el primer element diagonal de la
-- matriu després de les tres transformacions.
theorem Hamiltonia4Transformada_entry_00
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n 0 0 =
      energiaDiagonal Ec ng n 0 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 1 -
            Ej ^ 2 /
              (4 * (energiaDiagonal Ec ng n 2 -
                Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))) := by
  rw [Hamiltonia4Transformada_apply]
  rw [L3_M_R3_entry_00]

  rw [transformacio_00_despres_R2]
  rw [transformacio_01_despres_R2]
  rw [transformacio_10_despres_R2]

  rw [r2_correccio_diagonal_11
    Ec Ej ng n h3 h2]

  unfold r3Coefficient
  field_simp [h1]
  <;> ring

lemma L3_M_R3_entry_11
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (1 : Fin 4) (1 : Fin 4) =
      M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Calculem el segon element diagonal de la
-- matriu després de les tres transformacions.
theorem Hamiltonia4Transformada_entry_11
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n 1 1 =
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) := by
  rw [Hamiltonia4Transformada_apply]
  rw [L3_M_R3_entry_11]
  exact r2_correccio_diagonal_11
    Ec Ej ng n h3 h2

lemma L3_M_R3_entry_22
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (2 : Fin 4) (2 : Fin 4) =
      M 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

lemma L2_M_R2_entry_22
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (2 : Fin 4) (2 : Fin 4) =
      M 2 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Calculem el tercer element diagonal de la
-- matriu després de les tres transformacions.
theorem Hamiltonia4Transformada_entry_22
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n 2 2 =
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 /
          (4 * energiaDiagonal Ec ng n 3) := by
  rw [Hamiltonia4Transformada_apply]
  rw [L3_M_R3_entry_22]
  rw [L2_M_R2_entry_22]
  rw [r1_correccio_diagonal_22_explicita
    Ec Ej ng n h3]

-- La tercera transformació conserva el quart element diagonal.
lemma L3_M_R3_entry_33
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L3Transmon r * M) *
      R3Transmon r) (3 : Fin 4) (3 : Fin 4) =
      M 3 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L3Transmon, R3Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La segona transformació conserva el quart element diagonal.
lemma L2_M_R2_entry_33
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) :
    ((L2Transmon r * M) *
      R2Transmon r) (3 : Fin 4) (3 : Fin 4) =
      M 3 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L2Transmon, R2Transmon,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- La primera transformació conserva el quart element diagonal.
lemma L1_M_R1_entry_33
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (r : ℝ) :
    ((L1Transmon r *
      Hamiltonia4RealMatrix Ec Ej ng n) *
      R1Transmon r) (3 : Fin 4) (3 : Fin 4) =
      energiaDiagonal Ec ng n 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ,
    L1Transmon, R1Transmon,
    Hamiltonia4RealMatrix,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]
  <;> ring

-- Calculem el quart element diagonal de la
-- matriu després de les tres transformacions.
theorem Hamiltonia4Transformada_entry_33
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Hamiltonia4Transformada Ec Ej ng n 3 3 =
      energiaDiagonal Ec ng n 3 := by
  rw [Hamiltonia4Transformada_apply]
  rw [L3_M_R3_entry_33]
  rw [L2_M_R2_entry_33]
  exact L1_M_R1_entry_33
    Ec Ej ng n (r1Coefficient Ec Ej ng n)

noncomputable def Hamiltonia4Diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 0 then
        energiaDiagonal Ec ng n 0 -
          Ej ^ 2 /
            (4 * (energiaDiagonal Ec ng n 1 -
              Ej ^ 2 /
                (4 * (energiaDiagonal Ec ng n 2 -
                  Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)))))
      else if i.val = 1 then
        energiaDiagonal Ec ng n 1 -
          Ej ^ 2 /
            (4 * (energiaDiagonal Ec ng n 2 -
              Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)))
      else if i.val = 2 then
        energiaDiagonal Ec ng n 2 -
          Ej ^ 2 /
            (4 * energiaDiagonal Ec ng n 3)
      else
        energiaDiagonal Ec ng n 3
    else
      0

theorem Hamiltonia4Transformada_eq_diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Hamiltonia4Transformada Ec Ej ng n =
      Hamiltonia4Diagonal Ec Ej ng n := by
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i
    · simp [Hamiltonia4Diagonal,
        Hamiltonia4Transformada_entry_00
          Ec Ej ng n h3 h2 h1]
    · simp [Hamiltonia4Diagonal,
        Hamiltonia4Transformada_entry_11
          Ec Ej ng n h3 h2]
    · simp [Hamiltonia4Diagonal,
        Hamiltonia4Transformada_entry_22
          Ec Ej ng n h3]
    · simp [Hamiltonia4Diagonal,
        Hamiltonia4Transformada_entry_33]
  · simp [Hamiltonia4Diagonal, hij]
    exact Hamiltonia4Transformada_es_diagonal
      Ec Ej ng n h3 h2 h1 i j hij

theorem Hamiltonia4Transformada_det
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (hL1 : (L1Transmon (r1Coefficient Ec Ej ng n)).det = 1)
    (hL2 : (L2Transmon (r2Coefficient Ec Ej ng n)).det = 1)
    (hL3 : (L3Transmon (r3Coefficient Ec Ej ng n)).det = 1)
    (hR1 : (R1Transmon (r1Coefficient Ec Ej ng n)).det = 1)
    (hR2 : (R2Transmon (r2Coefficient Ec Ej ng n)).det = 1)
    (hR3 : (R3Transmon (r3Coefficient Ec Ej ng n)).det = 1) :
    (Hamiltonia4Transformada Ec Ej ng n).det =
      (Hamiltonia4RealMatrix Ec Ej ng n).det := by
  unfold Hamiltonia4Transformada
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  simp [hL1, hL2, hL3, hR1, hR2, hR3]

-- R2 té zeros per sobre de la diagonal.
lemma R2_lower (r : ℝ) :
    ∀ i j : Fin 4, i < j → R2Transmon r i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [R2Transmon] at *

-- R3 té zeros per sobre de la diagonal.
lemma R3_lower (r : ℝ) :
    ∀ i j : Fin 4, i < j → R3Transmon r i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [R3Transmon] at *

-- L2 té zeros per sota de la diagonal.
lemma L2_upper (r : ℝ) :
    ∀ i j : Fin 4, j < i → L2Transmon r i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [L2Transmon] at *

-- L3 té zeros per sota de la diagonal.
lemma L3_upper (r : ℝ) :
    ∀ i j : Fin 4, j < i → L3Transmon r i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [L3Transmon] at *

lemma R2_diag (r : ℝ) :
    ∏ i : Fin 4, (R2Transmon r) i i = 1 := by
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  norm_num [R2Transmon]

lemma R3_diag (r : ℝ) :
    ∏ i : Fin 4, (R3Transmon r) i i = 1 := by
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  norm_num [R3Transmon]

lemma L2_diag (r : ℝ) :
    ∏ i : Fin 4, (L2Transmon r) i i = 1 := by
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  norm_num [L2Transmon]

lemma L3_diag (r : ℝ) :
    ∏ i : Fin 4, (L3Transmon r) i i = 1 := by
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  norm_num [L3Transmon]

-- Determinants
lemma R2_det (r : ℝ) :
    (R2Transmon r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular
    (R2Transmon r) (R2_lower r)]
  exact R2_diag r

lemma R3_det (r : ℝ) :
    (R3Transmon r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular
    (R3Transmon r) (R3_lower r)]
  exact R3_diag r

lemma L2_det (r : ℝ) :
    (L2Transmon r).det = 1 := by
  have h : (L2Transmon r).IsUpperTriangular := L2_upper r
  rw [Matrix.det_of_upperTriangular h]
  exact L2_diag r

lemma L3_det (r : ℝ) :
    (L3Transmon r).det = 1 := by
  have h : (L3Transmon r).IsUpperTriangular := L3_upper r
  rw [Matrix.det_of_upperTriangular h]
  exact L3_diag r

lemma R1_det (r : ℝ) :
    (R1Transmon r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular
    (R1Transmon r) (R1_lower r)]
  exact R1_diag r

-- L1 és triangular superior.
lemma L1_upper (r : ℝ) :
    (L1Transmon r).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [L1Transmon] at *

lemma L1_det (r : ℝ) :
    (L1Transmon r).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (L1_upper r)]
  exact L1_diag r

-- Teorema global conservació determinant
theorem Hamiltonia4Transformada_det_global
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    (Hamiltonia4Transformada Ec Ej ng n).det =
      (Hamiltonia4RealMatrix Ec Ej ng n).det := by
  unfold Hamiltonia4Transformada
  rw [Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul]
  simp [L1_det, R1_det, L2_det, R2_det,
    L3_det, R3_det]

lemma Hamiltonia4Diagonal_eq_diagonal
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Hamiltonia4Diagonal Ec Ej ng n =
      Matrix.diagonal
        (fun i : Fin 4 =>
          Hamiltonia4Diagonal Ec Ej ng n i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [Hamiltonia4Diagonal, hij]

theorem Hamiltonia4Diagonal_det
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    (Hamiltonia4Diagonal Ec Ej ng n).det =
      ∏ i : Fin 4, Hamiltonia4Diagonal Ec Ej ng n i i := by
  rw [Hamiltonia4Diagonal_eq_diagonal Ec Ej ng n h3 h2 h1]
  rw [Matrix.det_diagonal]
  simp

theorem Hamiltonia4_det_producte_pivots
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    (Hamiltonia4RealMatrix Ec Ej ng n).det =
      ∏ i : Fin 4, Hamiltonia4Diagonal Ec Ej ng n i i := by
  rw [← Hamiltonia4Transformada_det_global]
  rw [Hamiltonia4Transformada_eq_diagonal
    Ec Ej ng n h3 h2 h1]
  exact Hamiltonia4Diagonal_det Ec Ej ng n h3 h2 h1

theorem Hamiltonia4_det_formula_explicita
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    (Hamiltonia4RealMatrix Ec Ej ng n).det =
      (energiaDiagonal Ec ng n 0 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 1 -
            Ej ^ 2 /
              (4 * (energiaDiagonal Ec ng n 2 -
                Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))))
      *
      (energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))
      *
      (energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))
      *
      energiaDiagonal Ec ng n 3 := by
  rw [Hamiltonia4_det_producte_pivots
    Ec Ej ng n h3 h2 h1]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_succ]
  simp [Hamiltonia4Diagonal]
  ring

theorem Hamiltonia4Transformada_trace
    (Ec Ej ng : ℝ)
    (n : ℤ)
    (h3 : energiaDiagonal Ec ng n 3 ≠ 0)
    (h2 :
      energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3) ≠ 0)
    (h1 :
      energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))) ≠ 0) :
    Matrix.trace (Hamiltonia4Transformada Ec Ej ng n) =
      (energiaDiagonal Ec ng n 0 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 1 -
            Ej ^ 2 /
              (4 * (energiaDiagonal Ec ng n 2 -
                Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))))
      +
      (energiaDiagonal Ec ng n 1 -
        Ej ^ 2 /
          (4 * (energiaDiagonal Ec ng n 2 -
            Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3))))
      +
      (energiaDiagonal Ec ng n 2 -
        Ej ^ 2 / (4 * energiaDiagonal Ec ng n 3)) +
      energiaDiagonal Ec ng n 3 := by
  simp [Matrix.trace, Fin.sum_univ_succ,
    Hamiltonia4Transformada_entry_00,
    Hamiltonia4Transformada_entry_11,
    Hamiltonia4Transformada_entry_22,
    Hamiltonia4Transformada_entry_33,
    Hamiltonia4Diagonal,
    h3, h2, h1]
  <;> ring

theorem Hamiltonia4RealMatrix_trace
    (Ec Ej ng : ℝ)
    (n : ℤ) :
    Matrix.trace (Hamiltonia4RealMatrix Ec Ej ng n) =
      energiaDiagonal Ec ng n 0 +
      energiaDiagonal Ec ng n 1 +
      energiaDiagonal Ec ng n 2 +
      energiaDiagonal Ec ng n 3 := by
  simp [Matrix.trace, Fin.sum_univ_succ,
    Hamiltonia4RealMatrix]
  ring

-- EN PROGRÉS / EN PROGRESO / IN PROGRESS

end Espectre_Transmon
