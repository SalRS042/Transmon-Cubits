import TFGLean.Basic
import Mathlib
import TFGLean.Hamiltonia_i_Algebra

/-
Salvador A. Rivas Sastre

Papà i mamà

Nostre Senyor ens Ampare
-/

/-
Partint de la forma trobada: a = i2√(η)(n - ng) + ϕ/4√(η), i sabent que ∃ un |0⟩ que és el
vercor de buït, junt que ϕ = ∂_n, impossem a|0⟩ i trobem una equació diferencial.
-/

namespace EstatFonamental

-- Part gaussiana de la funció d'ona.
noncomputable def gauss (η ng n : ℝ) : ℝ :=
  Real.exp (-4 * η * (n - ng)^2)

-- Derivada de l'exponent.
theorem hasDerivAt_exponent (η ng n : ℝ) :
    HasDerivAt
      (fun x : ℝ => -4 * η * (x - ng)^2) (-8 * η * (n - ng)) n := by
  have h :=
    (((hasDerivAt_id n).sub_const ng).pow 2).const_mul
      (-4 * η)
  convert h using 1 <;>
  norm_num
  <;> ring

-- Derivada de la funció gaussiana.
theorem hasDerivAt_gauss (η ng n : ℝ) : HasDerivAt (gauss η ng)
      (-8 * η * (n - ng) * gauss η ng n) n := by
  unfold gauss
  have h := (Real.hasDerivAt_exp
    (-4 * η * (n - ng)^2)).comp n
      (hasDerivAt_exponent η ng n)
  convert h using 1
  · ext x
    congr 1
  · ring

-- Equació diferencial de l'estat fonamental.
theorem equacio_diferencial_gauss (η ng n : ℝ) :
    deriv (gauss η ng) n + 8 * η * (n - ng) * gauss η ng n = 0 := by
  have h := (hasDerivAt_gauss η ng n).deriv
  rw [h]
  ring

-- Operador diferencial associat a l'aniquilació.
noncomputable def OpAniquilacioReduit (η ng : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun n => deriv ψ n + 8 * η * (n - ng) * ψ n

-- La funció gaussiana és anul·lada per l'operador.
theorem gauss_es_vacuum (η ng : ℝ) :
    OpAniquilacioReduit η ng (gauss η ng) = 0 := by
  funext n
  exact equacio_diferencial_gauss η ng n

-- Forma explícita de la condició de buit.
theorem condicio_vacuum_gauss (η ng n : ℝ) :
    OpAniquilacioReduit η ng (gauss η ng) n = 0 := by
  exact congrFun (gauss_es_vacuum η ng) n

-- Operador de creació reduït.
noncomputable def OpCreacioReduit (η ng : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun n => deriv ψ n - 8 * η * (n - ng) * ψ n

-- Acció de l'operador de creació sobre la gaussiana.
theorem OpCreacioReduit_gauss_apply (η ng n : ℝ) :
    OpCreacioReduit η ng (gauss η ng) n = -16 * η * (n - ng) * gauss η ng n := by
  unfold OpCreacioReduit
  rw [(hasDerivAt_gauss η ng n).deriv]
  ring

-- Definició del primer estat excitat, sense normalitzar.
noncomputable def estatExcitatPrimer (η ng : ℝ) : ℝ → ℝ :=
  OpCreacioReduit η ng (gauss η ng)

-- Forma explícita del primer estat excitat.
theorem estatExcitatPrimer_formula (η ng n : ℝ) :
    estatExcitatPrimer η ng n = -16 * η * (n - ng) * gauss η ng n := by
  exact OpCreacioReduit_gauss_apply η ng n

-- Família d'estats excitats obtinguts
-- per aplicacions successives de l'operador de creació.
noncomputable def familiaExcitada (η ng : ℝ) : ℕ → (ℝ → ℝ)
  | 0 => gauss η ng
  | k + 1 =>
      OpCreacioReduit η ng
        (familiaExcitada η ng k)

-- L'estat fonamental és el primer element de la família.
theorem familiaExcitada_zero (η ng : ℝ) :
    familiaExcitada η ng 0 = gauss η ng := by
  rfl

-- El primer estat excitat és el segon element de la família.
theorem familiaExcitada_un (η ng : ℝ) :
    familiaExcitada η ng 1 =
      estatExcitatPrimer η ng := by
  rfl

-- Relació recursiva entre estats consecutius.
theorem familiaExcitada_succ (η ng : ℝ) (k : ℕ) :
    familiaExcitada η ng (k + 1) =
      OpCreacioReduit η ng
        (familiaExcitada η ng k) := by
  rfl

-- DEMOSTRACIÓ EQUACIÓ DIFERENCIAL I DEMOSTRACIÓ SOLUCIÓ FONAMENTAL

-- Funció d'ona de l'estat fonamental,
-- incloent-hi la constant de normalització.
noncomputable def psi0 (η ng : ℝ) : ℝ → ℝ :=
  fun n =>
    Real.rpow (8 * η / Real.pi) (1 / 4 : ℝ) *
      gauss η ng n

-- Derivada de la funció d'ona completa.
theorem hasDerivAt_psi0 (η ng n : ℝ) :
    HasDerivAt
      (psi0 η ng)
      (-8 * η * (n - ng) * psi0 η ng n) n := by
  unfold psi0
  have h :=
    (hasDerivAt_gauss η ng n).const_mul
      (Real.rpow (8 * η / Real.pi) (1 / 4 : ℝ))
  convert h using 1 <;> ring

-- La funció d'ona completa satisfà l'equació diferencial.
theorem psi0_satisfies_equation
    (η ng n : ℝ) :
    deriv (psi0 η ng) n
      + 8 * η * (n - ng) * psi0 η ng n = 0 := by
  have h := (hasDerivAt_psi0 η ng n).deriv
  rw [h]
  ring

-- Factor integrant de l'equació diferencial.
noncomputable def factorIntegrant (η ng n : ℝ) : ℝ :=
  Real.exp (4 * η * (n - ng)^2)

-- Derivada del factor integrant.
theorem hasDerivAt_factorIntegrant (η ng n : ℝ) :
    HasDerivAt
      (factorIntegrant η ng)
      (8 * η * (n - ng) * factorIntegrant η ng n) n := by
  unfold factorIntegrant
  have hid : HasDerivAt (fun x : ℝ => x - ng) 1 n := by
    simpa using (hasDerivAt_id n).sub_const ng
  have hsq :
      HasDerivAt
        (fun x : ℝ => (x - ng)^2)
        (2 * (n - ng)) n := by
    convert hid.pow 2 using 1 <;> norm_num
  have hpoly :
      HasDerivAt
        (fun x : ℝ => 4 * η * (x - ng)^2)
        (8 * η * (n - ng)) n := by
    convert hsq.const_mul (4 * η) using 1 <;> ring
  have h := (Real.hasDerivAt_exp
    (4 * η * (n - ng)^2)).comp n hpoly
  convert h using 1
  · ext x
    rfl
  · ring

-- Regla del producte amb el factor integrant.
theorem hasDerivAt_factorIntegrant_mul
    (η ng : ℝ)
    (ψ : ℝ → ℝ)
    (n : ℝ)
    (hψ : HasDerivAt ψ (deriv ψ n) n) :
    HasDerivAt
      (fun x => factorIntegrant η ng x * ψ x)
      (factorIntegrant η ng n *
        (deriv ψ n +
          8 * η * (n - ng) * ψ n)) n := by
  have hμ := hasDerivAt_factorIntegrant η ng n
  have hprod := hμ.mul hψ
  convert hprod using 1 <;> ring

-- Si ψ satisfà l'equació diferencial,
-- el producte amb el factor integrant té derivada zero.
theorem factorIntegrant_mul_deriv_zero
    (η ng : ℝ)
    (ψ : ℝ → ℝ)
    (n : ℝ)
    (hψ : HasDerivAt ψ (deriv ψ n) n)
    (hODE :
      deriv ψ n +
        8 * η * (n - ng) * ψ n = 0) :
    HasDerivAt
      (fun x => factorIntegrant η ng x * ψ x)
      0 n := by
  have h :=
    hasDerivAt_factorIntegrant_mul η ng ψ n hψ
  rw [hODE] at h
  simpa using h

-- El producte del factor integrant per qualsevol
-- solució de l'equació diferencial és constant.
theorem factorIntegrant_mul_is_constant (η ng : ℝ) (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hODE :
      ∀ n : ℝ,
        deriv ψ n +
          8 * η * (n - ng) * ψ n = 0)
    (x y : ℝ) : factorIntegrant η ng x * ψ x = factorIntegrant η ng y * ψ y := by
  have hμ :
      Differentiable ℝ (factorIntegrant η ng) := by
    unfold factorIntegrant
    fun_prop
  have hprod :
      Differentiable ℝ
        (fun t => factorIntegrant η ng t * ψ t) :=
    hμ.mul hψ
  have hzero :
      ∀ t : ℝ,
        deriv
          (fun t => factorIntegrant η ng t * ψ t)
          t = 0 := by
    intro t
    have ht :=
      hasDerivAt_factorIntegrant_mul
        η ng ψ t
        (hψ.differentiableAt.hasDerivAt)
    rw [hODE t] at ht
    simpa using ht.deriv
  exact is_const_of_deriv_eq_zero
    hprod hzero x y

-- Qualsevol solució diferenciable de l'equació
-- és proporcional a la gaussiana fonamental.
theorem solution_eq_const_mul_gauss (η ng : ℝ) (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hODE :
      ∀ n : ℝ,
        deriv ψ n +
          8 * η * (n - ng) * ψ n = 0)
    (n : ℝ) :
    ψ n = ψ ng * gauss η ng n := by
  have hconst :=
    factorIntegrant_mul_is_constant
      η ng ψ hψ hODE n ng
  simp [factorIntegrant] at hconst
  have hcancel :
      Real.exp (-4 * η * (n - ng)^2) *
        Real.exp (4 * η * (n - ng)^2) = 1 := by
    rw [← Real.exp_add]
    have hs :
        (-4 * η * (n - ng)^2) +
          (4 * η * (n - ng)^2) = 0 := by ring
    rw [hs]
    exact Real.exp_zero
  calc
    ψ n =
        (Real.exp (-4 * η * (n - ng)^2) *
          Real.exp (4 * η * (n - ng)^2)) *
          ψ n := by
            rw [hcancel]
            simp
    _ =
        Real.exp (-4 * η * (n - ng)^2) *
          (Real.exp (4 * η * (n - ng)^2) * ψ n) := by
            ring
    _ =
        Real.exp (-4 * η * (n - ng)^2) * ψ ng := by
            rw [hconst]
    _ = ψ ng * gauss η ng n := by
          unfold gauss
          ring

-- Integral gaussiana amb el paràmetre 8η.
theorem integral_gaussiana (η : ℝ) :
    (∫ x : ℝ, Real.exp (-8 * η * x^2)) = Real.sqrt (Real.pi / (8 * η)) := by
  convert integral_gaussian (8 * η) using 1 <;> ring

-- Positivitat del resultat de la integral quan η > 0.
theorem integral_gaussiana_pos (η : ℝ) (hη : 0 < η) :
    0 < ∫ x : ℝ, Real.exp (-8 * η * x^2) := by
  rw [integral_gaussiana]
  positivity

-- Integral gaussiana per a un paràmetre positiu.
theorem integral_gaussiana_Param_Pos
    (η : ℝ) (hη : 0 < η) :
    ∫ x : ℝ, Real.exp (-8 * η * x^2) =
      Real.sqrt (Real.pi / (8 * η)) := by
  have hb : 0 < 8 * η := by positivity
  convert integral_gaussian (8 * η) using 1 <;> ring

-- La integral gaussiana no canvia quan desplacem
-- el centre de la gaussiana.
theorem integral_gaussiana_desplacada (η ng : ℝ) (hη : 0 < η) :
    ∫ x : ℝ, Real.exp (-8 * η * (x - ng)^2) = Real.sqrt (Real.pi / (8 * η)) := by
  have hb : 0 < 8 * η := by positivity
  let f : ℝ → ℝ := fun x => x + ng
  have hpres : MeasureTheory.MeasurePreserving f := by
    exact MeasureTheory.measurePreserving_add_right
      MeasureTheory.volume ng
  have hemb : MeasurableEmbedding f := by
    exact (Homeomorph.addRight ng).measurableEmbedding
  calc
    ∫ x : ℝ, Real.exp (-8 * η * (x - ng)^2)
        = ∫ x : ℝ, Real.exp (-8 * η * x^2) := by
          symm
          convert hpres.integral_comp hemb
            (fun x : ℝ => Real.exp (-8 * η * (x - ng)^2)) using 1
          · congr 1
            funext x
            dsimp [f]
            congr 2
            ring
    _ = Real.sqrt (Real.pi / (8 * η)) :=
      integral_gaussiana_Param_Pos η hη

-- Expressió explícita del quadrat de la funció d'ona.
lemma rpow_quarter_sq (x : ℝ) (hx : 0 < x) :
    x.rpow (1 / 4 : ℝ) ^ 2 = x.rpow (1 / 2 : ℝ) := by
  change (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ)
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem psi0_sq_formula (η ng n : ℝ) (hη : 0 < η) :
    psi0 η ng n ^ 2 = (8 * η / Real.pi) ^ (1 / 2 : ℝ) * Real.exp (-8 * η * (n - ng)^2) := by
  unfold psi0 gauss
  have hx : 0 < 8 * η / Real.pi := by positivity
  have hpow :
      (8 * η / Real.pi).rpow (1 / 4 : ℝ) ^ 2 =
      (8 * η / Real.pi).rpow (1 / 2 : ℝ) := by
    exact rpow_quarter_sq _ hx
  rw [mul_pow, hpow]
  have hbase :
      (8 * η / Real.pi).rpow (1 / 2 : ℝ) =
      (8 * η / Real.pi) ^ (1 / 2 : ℝ) := by
    rfl
  apply congrArg (fun z : ℝ => (8 * η / Real.pi) ^ (1 / 2 : ℝ) * z)
  rw [← Real.exp_natCast_mul]
  congr 1
  norm_num
  ring

-- Normalització de la funció d'ona de l'estat fonamental.
theorem psi0_normalitzada (η ng : ℝ) (hη : 0 < η) :
    ∫ n : ℝ, (psi0 η ng n)^2 = 1 := by
  calc
    ∫ n : ℝ, (psi0 η ng n)^2 =
        (8 * η / Real.pi) ^ (1 / 2 : ℝ) *
          ∫ n : ℝ, Real.exp (-8 * η * (n - ng)^2) := by
      calc
        ∫ n : ℝ, (psi0 η ng n)^2 =
            ∫ n : ℝ,
              (8 * η / Real.pi) ^ (1 / 2 : ℝ) *
                Real.exp (-8 * η * (n - ng)^2) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with n
          exact psi0_sq_formula η ng n hη
        _ = _ := by
          rw [MeasureTheory.integral_const_mul]
    _ = 1 := by
      rw [integral_gaussiana_desplacada η ng hη]
      have ha : 0 < 8 * η / Real.pi := by positivity
      rw [Real.sqrt_eq_rpow]
      rw [← Real.mul_rpow (le_of_lt ha)
        (by positivity : 0 ≤ Real.pi / (8 * η))]
      have h : (8 * η / Real.pi) *
          (Real.pi / (8 * η)) = 1 := by
        field_simp
      rw [h]
      norm_num

-- Fi demostració eq i solució

end EstatFonamental

-- Nou namespace

namespace OperadorsDiferencials

-- Inclusió d'una funció real en les funcions complexes.
noncomputable def psi0Complex (η ng : ℝ) : ℝ → ℂ :=
  fun n => (EstatFonamental.psi0 η ng n : ℂ)

-- Operador d'aniquilació en la representació contínua.
noncomputable def OpAniquilacio
    (η ng : ℝ)
    (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun n =>
    Complex.I *
      (2 * Real.sqrt η * (n - ng) * ψ n +
        (1 / (4 * Real.sqrt η)) * deriv ψ n)

-- La derivada de la funció d'ona complexa.
lemma hasDerivAt_ofReal (f : ℝ → ℝ) (n f' : ℝ) (h : HasDerivAt f f' n) :
    HasDerivAt (fun x : ℝ => (f x : ℂ)) (f' : ℂ) n := by
  have hf : HasFDerivAt f
      (ContinuousLinearMap.smulRight
        (1 : ℝ →L[ℝ] ℝ) f') n := by
    exact h.hasFDerivAt
  have houter :
      HasFDerivAt (⇑Complex.ofRealCLM)
        Complex.ofRealCLM (f n) :=
    Complex.ofRealCLM.hasFDerivAt
  have hc :=
    HasFDerivAt.comp n houter hf
  have hderiv := hc.hasDerivAt
  have hfun :
      (fun x : ℝ => (f x : ℂ)) =
        Complex.ofRealCLM ∘ f := by
    funext x
    rfl
  rw [hfun]
  convert hderiv using 1
  · simp

theorem deriv_psi0Complex (η ng n : ℝ) :
    deriv (psi0Complex η ng) n =
      ((-8 * η * (n - ng) *
        EstatFonamental.psi0 η ng n : ℝ) : ℂ) := by
  have hdiff :
      DifferentiableAt ℝ
        (EstatFonamental.psi0 η ng) n := by
    unfold EstatFonamental.psi0 EstatFonamental.gauss
    fun_prop
  have hreal :=
    hdiff.hasDerivAt
  have hcomplex :=
    hasDerivAt_ofReal
      (EstatFonamental.psi0 η ng)
      n
      (deriv (EstatFonamental.psi0 η ng) n)
      hreal
  have hψ :=
    EstatFonamental.psi0_satisfies_equation η ng n
  have hψ' :
      deriv (EstatFonamental.psi0 η ng) n =
        -8 * η * (n - ng) *
          EstatFonamental.psi0 η ng n := by
    linarith [hψ]
  have hfinal := congrArg (fun x : ℝ => (x : ℂ)) hψ'
  exact hcomplex.deriv.trans hfinal

-- L'estat fonamental és anul·lat per l'operador d'aniquilació.
theorem OpAniquilacio_psi0_zero (η ng : ℝ) (hη : 0 < η) :
    OpAniquilacio η ng (psi0Complex η ng) = 0 := by
  funext n
  unfold OpAniquilacio
  rw [OperadorsDiferencials.deriv_psi0Complex η ng n]
  unfold psi0Complex
  have hsqrt : Real.sqrt η ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hη)
  have hsqrt_sq : (Real.sqrt η) ^ 2 = η := by
    exact Real.sq_sqrt (le_of_lt hη)
  have hsqrtC : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast hsqrt
  have hsqrt_sqC :
      (Real.sqrt η : ℂ) ^ 2 = (η : ℂ) := by
    exact_mod_cast hsqrt_sq
  simp only [Pi.zero_apply]
  rw [show (↑n - ↑ng : ℂ) = ↑(n - ng) by
    exact (Complex.ofReal_sub n ng).symm]

  have hcancel :
      2 * (Real.sqrt η : ℂ) * (↑(n - ng) : ℂ) *
          (EstatFonamental.psi0 η ng n : ℂ) +
        (1 / (4 * (Real.sqrt η : ℂ))) *
          (-8 * (η : ℂ) * (↑(n - ng) : ℂ) *
            (EstatFonamental.psi0 η ng n : ℂ)) = 0 := by
    field_simp
    rw [hsqrt_sqC]
    <;> ring
  convert congrArg (fun z : ℂ => Complex.I * z) hcancel using 1
  <;> push_cast
  <;> ring

-- 


end OperadorsDiferencials
