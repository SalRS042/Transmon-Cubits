import TFGLean.Basic
import Mathlib

/-
Salvador A. Rivas Sastre

Papà i mamà.
Nostre Senyor ens ampare.


El primer que farem serà definir el hamiltonià del transmon, 
on hem de tindre en compte que les variables són complexes.

Tenim un hamiltonià quàntic, que és el hamiltonià del Transmon. Abans d'escriure'l
hem de definir la base de la càrrega, en la que està escrit H, i després l'operador
de càrrega, a continuació definim l'operador d'enharmonia, el cos(φ) i després definirem
el hamiltonià

Definimr un namespace de hamiltonià
-/

namespace Hamiltonia_Single
open Hamiltonia_Single

inductive Estat_Carrega where
  | ket (n : ℤ)
deriving DecidableEq, Repr

abbrev Base_Carrega := Estat_Carrega → ℂ

-- definimt |n⟩
def ket_n (n : ℤ) : Base_Carrega :=
  fun state =>
    if state = Estat_Carrega.ket n then 1 else 0

-- Valor de càrrega associat a cada estat de la base

def valorCarrega : Estat_Carrega → ℂ
  | Estat_Carrega.ket n => (n : ℂ)

-- Operador nombre en la base de càrrega: n |m⟩ = m |m⟩

noncomputable def OpN_Carrega : Module.End ℂ Base_Carrega where
  toFun ψ state := valorCarrega state * ψ state
  map_add' := by
    intro ψ χ
    funext state
    simp [mul_add]
  map_smul' := by
    intro c ψ
    funext state
    --
    simp [mul_assoc, mul_comm]

-- Demostrem que els estats de càrrega són vectors propis de l'operador nombre.

theorem OpN_Carrega_ket (n : ℤ) :
    OpN_Carrega (ket_n n) = (n : ℂ) • ket_n n := by
  ext state
  by_cases h : state = Estat_Carrega.ket n
  · subst state
    simp [OpN_Carrega, ket_n, valorCarrega]
  · simp [OpN_Carrega, ket_n, valorCarrega, h]

-- Operador de càrrega amb offset ng:
-- n - ng I

noncomputable def OpN_Carrega_amb_offset (ng : ℝ) :
    Module.End ℂ Base_Carrega :=
  OpN_Carrega - (ng : ℂ) • (1 : Module.End ℂ Base_Carrega)

-- Aacció de l'operador desplaçat.

theorem OpN_Carrega_amb_offset_ket (n : ℤ) (ng : ℝ) :
    OpN_Carrega_amb_offset ng (ket_n n) =
      ((n : ℂ) - (ng : ℂ)) • ket_n n := by
  rw [OpN_Carrega_amb_offset]
  change OpN_Carrega (ket_n n) -
      (ng : ℂ) • (1 : Module.End ℂ Base_Carrega) (ket_n n) =
      ((n : ℂ) - (ng : ℂ)) • ket_n n
  rw [OpN_Carrega_ket]
  simp only [one_apply_eq_self]
  rw [sub_smul]

-- Acció del quadrat de l'operador.

theorem OpN_Carrega_amb_offset_sq_ket (n : ℤ) (ng : ℝ) :
    (OpN_Carrega_amb_offset ng *
      OpN_Carrega_amb_offset ng) (ket_n n) =
      (((n : ℂ) - (ng : ℂ))^2) • ket_n n := by
  change OpN_Carrega_amb_offset ng
    (OpN_Carrega_amb_offset ng (ket_n n)) =
      (((n : ℂ) - (ng : ℂ))^2) • ket_n n
  rw [OpN_Carrega_amb_offset_ket]
  rw [map_smul]
  rw [OpN_Carrega_amb_offset_ket]
  simp [pow_two, mul_smul]

-- Hamiltonià de E_C en representació de càrrega H_C = 4 Ec (n - ng I)^2

noncomputable def OpH_Carrega_Base (Ec ng : ℝ) :
    Module.End ℂ Base_Carrega :=
  ((4 : ℂ) * (Ec : ℂ)) •
    (OpN_Carrega_amb_offset ng *
      OpN_Carrega_amb_offset ng)

-- Acció del hamiltonià

theorem OpH_Carrega_Base_ket (n : ℤ) (Ec ng : ℝ) :
    OpH_Carrega_Base Ec ng (ket_n n) =
      (((4 : ℂ) * (Ec : ℂ) * ((n : ℂ) - (ng : ℂ))^2)) • ket_n n := by
  change ((4 : ℂ) * (Ec : ℂ)) •
    ((OpN_Carrega_amb_offset ng *
      OpN_Carrega_amb_offset ng) (ket_n n)) =
      (((4 : ℂ) * (Ec : ℂ) * ((n : ℂ) - (ng : ℂ))^2)) • ket_n n
  rw [OpN_Carrega_amb_offset_sq_ket]
  rw [smul_smul]

-- Operador que augmenta la càrrega en una unitat.

noncomputable def OpShiftUp :
    Module.End ℂ Base_Carrega where
  toFun ψ := fun
    | Estat_Carrega.ket m => ψ (Estat_Carrega.ket (m - 1))
  map_add' := by
    intro ψ χ
    funext state
    cases state
    rfl
  map_smul' := by
    intro c ψ
    funext state
    cases state
    simp

-- Operador que disminueix la càrrega en una unitat.
noncomputable def OpShiftDown :
    Module.End ℂ Base_Carrega where
  toFun ψ := fun
    | Estat_Carrega.ket m => ψ (Estat_Carrega.ket (m + 1))
  map_add' := by
    intro ψ χ
    funext state
    cases state
    rfl
  map_smul' := by
    intro c ψ
    funext state
    cases state
    simp

theorem OpShiftUp_ket (n : ℤ) :
    OpShiftUp (ket_n n) = ket_n (n + 1) := by
  ext state
  cases state with
  | ket m =>
      have h : m - 1 = n ↔ m = n + 1 := by omega
      simp [OpShiftUp, ket_n, h]

theorem OpShiftDown_ket (n : ℤ) :
    OpShiftDown (ket_n n) = ket_n (n - 1) := by
  ext state
  cases state with
  | ket m =>
      have h : m + 1 = n ↔ m = n - 1 := by omega
      simp [OpShiftDown, ket_n, h]

-- Terme de Josephson en la representació de càrrega
noncomputable def OpH_Josephson_Carrega (Ej : ℝ) :
    Module.End ℂ Base_Carrega :=
  (-((Ej : ℂ) / 2)) • (OpShiftUp + OpShiftDown)


-- Acció del terme de Josephson sobre
theorem OpH_Josephson_Carrega_ket (n : ℤ) (Ej : ℝ) :
    OpH_Josephson_Carrega Ej (ket_n n) =
      (-((Ej : ℂ) / 2)) •
        (ket_n (n + 1) + ket_n (n - 1)) := by
  unfold OpH_Josephson_Carrega
  change
    (-((Ej : ℂ) / 2)) •
      (OpShiftUp (ket_n n) + OpShiftDown (ket_n n)) =
    (-((Ej : ℂ) / 2)) •
      (ket_n (n + 1) + ket_n (n - 1))
  rw [OpShiftUp_ket, OpShiftDown_ket]

-- Hamiltonià complet del transmon en la base de càrrega.
noncomputable def OpH_Transmon_Carrega (Ec Ej ng : ℝ) :
    Module.End ℂ Base_Carrega :=
  OpH_Carrega_Base Ec ng + OpH_Josephson_Carrega Ej

-- Acció de l'hamiltonià complet sobre un estat de càrrega |n⟩.
theorem OpH_Transmon_Carrega_ket
    (n : ℤ) (Ec Ej ng : ℝ) :
    OpH_Transmon_Carrega Ec Ej ng (ket_n n) =
      (((4 : ℂ) * (Ec : ℂ) *
        ((n : ℂ) - (ng : ℂ))^2) • ket_n n)
      + (-((Ej : ℂ) / 2)) •
        (ket_n (n + 1) + ket_n (n - 1)) := by
  change
    OpH_Carrega_Base Ec ng (ket_n n)
      + OpH_Josephson_Carrega Ej (ket_n n) =
    _
  rw [OpH_Carrega_Base_ket]
  rw [OpH_Josephson_Carrega_ket]

-- Els estats de càrrega diferents són linealment independents.

lemma ket_n_eval (s : ℤ →₀ ℂ) (n : ℤ) :
    (∑ x ∈ s.support, s x • ket_n x)
      (Estat_Carrega.ket n) = s n := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [ket_n, smul_eq_mul]
  simp only [Estat_Carrega.ket.injEq]
  simp_rw [mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm]
  symm
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [Ne.symm hbn]
  · intro hn
    by_contra hne
    simp only [ite_eq_left rfl] at *
    exact hn (Finsupp.mem_support_iff.mpr hne)

theorem ket_n_linearIndependent :
    LinearIndependent ℂ (ket_n : ℤ → Base_Carrega) := by
  classical
  rw [linearIndependent_iff]
  intro s hs
  ext n
  have h := congrFun hs (Estat_Carrega.ket n)
  rw [Finsupp.linearCombination_apply] at h
  have h' :
      (∑ x ∈ s.support, s x • ket_n x)
        (Estat_Carrega.ket n) = (0 : ℂ) := by
    simpa only [Finsupp.sum, Pi.zero_apply] using h
  rw [ket_n_eval] at h'
  exact h'

-- definim l'espai de combinacions lineals finites dels estats de càrrega.
abbrev Carrega_Finita := ℤ →₀ ℂ

-- introduïm combinacions lineals finites en l'espai de funcions.
def inclusio_Carrega (s : Carrega_Finita) : Base_Carrega :=
  fun state =>
    match state with
    | Estat_Carrega.ket n => s n

-- La inclusió és injectiva.
theorem inclusio_Carrega_injective : Function.Injective inclusio_Carrega := by
  intro s t h
  ext n
  have hn := congrFun h (Estat_Carrega.ket n)
  exact hn

-- Inclusió lineal de les càrregues finites en la base de càrrega
noncomputable def inclusio_Carrega_Lin :
    Carrega_Finita →ₗ[ℂ] Base_Carrega where
  toFun := inclusio_Carrega
  map_add' := by
    intro s t
    funext state
    cases state with
    | ket n =>
        simp [inclusio_Carrega]
  map_smul' := by
    intro c s
    funext state
    cases state with
    | ket n =>
        simp [inclusio_Carrega]

theorem ket_n_sum_eq (s : Carrega_Finita) : (∑ n ∈ s.support, s n • ket_n n) =
    inclusio_Carrega s := by
  classical
  funext state
  cases state with
  | ket n =>
      rw [ket_n_eval]
      rfl

-- Operador que augmenta la càrrega en una unitat
noncomputable def OpShiftUp_Finita :
    Module.End ℂ Carrega_Finita :=
  Finsupp.lmapDomain ℂ ℂ (fun n : ℤ => n + 1)

-- Operador que disminueix la càrrega en una unitat.
noncomputable def OpShiftDown_Finita :
    Module.End ℂ Carrega_Finita :=
  Finsupp.lmapDomain ℂ ℂ (fun n : ℤ => n - 1)

-- Estat de càrrega |n⟩ dins de l'espai de suport finit.
noncomputable def ket_n_Finita (n : ℤ) : Carrega_Finita :=
  Finsupp.single n 1

-- acció operador de pujada
theorem OpShiftUp_Finita_ket (n : ℤ) :
    OpShiftUp_Finita (ket_n_Finita n) =
      ket_n_Finita (n + 1) := by
  simp [OpShiftUp_Finita, ket_n_Finita]

-- acció de baixada
theorem OpShiftDown_Finita_ket (n : ℤ) :
    OpShiftDown_Finita (ket_n_Finita n) =
      ket_n_Finita (n - 1) := by
  simp [OpShiftDown_Finita, ket_n_Finita]

-- Operador nombre sobre l'espai de càrrega finita.
-- Cada coeficient s(n) es multiplica pel valor de càrrega n.
noncomputable def OpN_Carrega_Finita :
    Module.End ℂ Carrega_Finita where
  toFun s :=
    Finsupp.onFinset s.support
      (fun n => (n : ℂ) * s n)
            (by
        intro n hn
        have hs : s n ≠ 0 := by
          intro h
          apply hn
          simp [h]
        exact (Finsupp.mem_support_iff.mpr hs))
  map_add' := by
    intro s t
    ext n
    simp [Finsupp.onFinset, mul_add]
  map_smul' := by
    intro c s
    ext n
    simp [Finsupp.onFinset, smul_eq_mul, mul_left_comm]

theorem OpN_Carrega_Finita_ket (n : ℤ) :
    OpN_Carrega_Finita (ket_n_Finita n) =
      (n : ℂ) • ket_n_Finita n := by
  ext m
  simp [OpN_Carrega_Finita, ket_n_Finita,
    Finsupp.onFinset, Finsupp.single_apply]
  by_cases h : m = n <;> simp [h]

-- Operador de càrrega amb desplaçament ng
noncomputable def OpN_Carrega_Finita_amb_offset (ng : ℝ) :
    Module.End ℂ Carrega_Finita :=
  OpN_Carrega_Finita -
    (ng : ℂ) • (1 : Module.End ℂ Carrega_Finita)

-- Acció de l'operador desplaçat sobre un estat de càrrega
theorem OpN_Carrega_Finita_amb_offset_ket (n : ℤ) (ng : ℝ) :
    OpN_Carrega_Finita_amb_offset ng (ket_n_Finita n) =
      ((n : ℂ) - (ng : ℂ)) • ket_n_Finita n := by
  rw [OpN_Carrega_Finita_amb_offset]
  change
    OpN_Carrega_Finita (ket_n_Finita n) -
      (ng : ℂ) •
        (1 : Module.End ℂ Carrega_Finita) (ket_n_Finita n) =
      ((n : ℂ) - (ng : ℂ)) • ket_n_Finita n
  rw [OpN_Carrega_Finita_ket]
  simp only [one_apply_eq_self]
  rw [sub_smul]

-- Quadrat de l'operador de càrrega desplaçat
theorem OpN_Carrega_Finita_amb_offset_sq_ket
    (n : ℤ) (ng : ℝ) :
    (OpN_Carrega_Finita_amb_offset ng *
      OpN_Carrega_Finita_amb_offset ng)
      (ket_n_Finita n) =
      (((n : ℂ) - (ng : ℂ))^2) •
        ket_n_Finita n := by
  change
    OpN_Carrega_Finita_amb_offset ng
      (OpN_Carrega_Finita_amb_offset ng
        (ket_n_Finita n)) =
      (((n : ℂ) - (ng : ℂ))^2) •
        ket_n_Finita n
  rw [OpN_Carrega_Finita_amb_offset_ket]
  rw [map_smul]
  rw [OpN_Carrega_Finita_amb_offset_ket]
  simp [pow_two, mul_smul]

-- Hamiltonià d'energia de càrrega en la base de càrrega finita
noncomputable def OpH_Carrega_Finita
    (Ec ng : ℝ) :
    Module.End ℂ Carrega_Finita :=
  ((4 : ℂ) * (Ec : ℂ)) •
    (OpN_Carrega_Finita_amb_offset ng *
      OpN_Carrega_Finita_amb_offset ng)

-- Acció de l'hamiltonià de càrrega sobre |n>
theorem OpH_Carrega_Finita_ket
    (n : ℤ) (Ec ng : ℝ) :
    OpH_Carrega_Finita Ec ng
      (ket_n_Finita n) =
      (((4 : ℂ) * (Ec : ℂ) *
        ((n : ℂ) - (ng : ℂ))^2)) •
        ket_n_Finita n := by
  change
    ((4 : ℂ) * (Ec : ℂ)) •
      ((OpN_Carrega_Finita_amb_offset ng *
        OpN_Carrega_Finita_amb_offset ng)
        (ket_n_Finita n)) =
    (((4 : ℂ) * (Ec : ℂ) *
      ((n : ℂ) - (ng : ℂ))^2)) •
      ket_n_Finita n
  rw [OpN_Carrega_Finita_amb_offset_sq_ket]
  rw [smul_smul]

-- Hamiltonià de Josephson en la base de càrrega finita
noncomputable def OpH_Josephson_Finita (Ej : ℝ) :
    Module.End ℂ Carrega_Finita :=
  (-((Ej : ℂ) / 2)) •
    (OpShiftUp_Finita + OpShiftDown_Finita)

-- Acció del terme de Josephson sobre |n>
theorem OpH_Josephson_Finita_ket
    (n : ℤ) (Ej : ℝ) :
    OpH_Josephson_Finita Ej (ket_n_Finita n) =
      (-((Ej : ℂ) / 2)) •
        (ket_n_Finita (n + 1) +
         ket_n_Finita (n - 1)) := by
  unfold OpH_Josephson_Finita
  change
    (-((Ej : ℂ) / 2)) •
      (OpShiftUp_Finita (ket_n_Finita n) +
       OpShiftDown_Finita (ket_n_Finita n)) =
    (-((Ej : ℂ) / 2)) •
      (ket_n_Finita (n + 1) +
       ket_n_Finita (n - 1))
  rw [OpShiftUp_Finita_ket, OpShiftDown_Finita_ket]

-- Hamiltonià complet del transmon en la base de càrrega finita
noncomputable def OpH_Transmon_Finita
    (Ec Ej ng : ℝ) :
    Module.End ℂ Carrega_Finita :=
  OpH_Carrega_Finita Ec ng +
    OpH_Josephson_Finita Ej

-- Acció de l'hamiltonià complet sobre un estat de càrrega
theorem OpH_Transmon_Finita_ket
    (n : ℤ) (Ec Ej ng : ℝ) :
    OpH_Transmon_Finita Ec Ej ng
      (ket_n_Finita n) =
      (((4 : ℂ) * (Ec : ℂ) *
        ((n : ℂ) - (ng : ℂ))^2) •
        ket_n_Finita n)
      +
      (-((Ej : ℂ) / 2)) •
        (ket_n_Finita (n + 1) +
         ket_n_Finita (n - 1)) := by
  change
    OpH_Carrega_Finita Ec ng (ket_n_Finita n) +
      OpH_Josephson_Finita Ej (ket_n_Finita n) =
    _
  rw [OpH_Carrega_Finita_ket]
  rw [OpH_Josephson_Finita_ket]

-- La inclusió transforma cada estat de càrrega finit
-- en el seu estat corresponent de la base original
theorem inclusio_Carrega_Lin_ket (n : ℤ) :
    inclusio_Carrega_Lin (ket_n_Finita n) =
      ket_n n := by
  ext state
  cases state with
  | ket m =>
      simp [inclusio_Carrega_Lin, inclusio_Carrega,
        ket_n_Finita, ket_n, Finsupp.single_apply]

-- Els dos hamiltonians coincideixen sobre els estats
-- de càrrega quan els relacionem mitjançant la inclusió
theorem OpH_Transmon_intertwining_ket
    (n : ℤ) (Ec Ej ng : ℝ) :
    OpH_Transmon_Carrega Ec Ej ng (ket_n n) =
      inclusio_Carrega_Lin
        (OpH_Transmon_Finita Ec Ej ng
          (ket_n_Finita n)) := by
  rw [OpH_Transmon_Carrega_ket]
  rw [OpH_Transmon_Finita_ket]
  simp only [map_add, map_smul,
    inclusio_Carrega_Lin_ket]

-- Reconstrucció d'un estat de càrrega finit
-- com a combinació lineal dels estats elementals.
theorem ket_n_Finita_sum_eq
    (s : Carrega_Finita) :
    (∑ n ∈ s.support, s n • ket_n_Finita n) = s := by
  classical
  ext m
  simp [ket_n_Finita, Finsupp.single_apply,
    eq_comm]

-- Intertwining dels hamiltonians sobre qualsevol
-- estat de càrrega de suport finit.
theorem OpH_Transmon_intertwining
    (s : Carrega_Finita) (Ec Ej ng : ℝ) :
    OpH_Transmon_Carrega Ec Ej ng
        (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin
        (OpH_Transmon_Finita Ec Ej ng s) := by
  classical
  rw [← ket_n_Finita_sum_eq s]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  rw [inclusio_Carrega_Lin_ket]
  exact OpH_Transmon_intertwining_ket x Ec Ej ng

-- Igualtat dels dos camins d'aplicació dels hamiltonians.
theorem OpH_Transmon_intertwining_Lin
    (Ec Ej ng : ℝ) :
    (OpH_Transmon_Carrega Ec Ej ng).comp
        inclusio_Carrega_Lin =
      inclusio_Carrega_Lin.comp
        (OpH_Transmon_Finita Ec Ej ng) := by
  apply LinearMap.ext
  intro s
  exact OpH_Transmon_intertwining s Ec Ej ng

  -- La inclusió preserva l'acció de l'operador de càrrega.
theorem OpN_Carrega_intertwining
    (s : Carrega_Finita) :
    OpN_Carrega (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin (OpN_Carrega_Finita s) := by
  classical
  ext state
  cases state with
  | ket n =>
      simp [OpN_Carrega, inclusio_Carrega_Lin,
        inclusio_Carrega, OpN_Carrega_Finita,
        valorCarrega]

-- La inclusió preserva el desplaçament cap amunt.
theorem OpShiftUp_intertwining
    (s : Carrega_Finita) :
    OpShiftUp (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin (OpShiftUp_Finita s) := by
  classical
  ext state
  cases state with
  | ket n =>
      change s (n - 1) =
        (Finsupp.sum s fun a => Finsupp.single (a + 1)) n
      rw [Finsupp.sum_apply]
      simp only [Finsupp.single_apply]
      rw [Finsupp.sum_eq_single (n - 1)]
      · simp
      · intro b hb
        intro hne
        have h : n ≠ b + 1 := by omega
        simp [h]
      · simp

-- La inclusió preserva el desplaçament cap avall.
theorem OpShiftDown_intertwining
    (s : Carrega_Finita) :
    OpShiftDown (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin (OpShiftDown_Finita s) := by
  classical
  ext state
  cases state with
  | ket n =>
      change s (n + 1) =
        (Finsupp.sum s fun a => Finsupp.single (a - 1)) n
      rw [Finsupp.sum_apply]
      simp only [Finsupp.single_apply]
      rw [Finsupp.sum_eq_single (n + 1)]
      · simp
      · intro b hb hne
        have h : n ≠ b - 1 := by omega
        simp [h]
      · simp

-- La inclusió preserva l'acció del terme de Josephson.
theorem OpH_Josephson_intertwining
    (s : Carrega_Finita) (Ej : ℝ) :
    OpH_Josephson_Carrega Ej
        (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin
        (OpH_Josephson_Finita Ej s) := by
  unfold OpH_Josephson_Carrega
    OpH_Josephson_Finita
  simp only [LinearMap.smul_apply, LinearMap.add_apply]
  rw [OpShiftUp_intertwining,
      OpShiftDown_intertwining]
  simp only [map_smul, map_add]

-- La inclusió preserva l'operador de càrrega desplaçat.
theorem OpN_Carrega_amb_offset_intertwining
    (s : Carrega_Finita) (ng : ℝ) :
    OpN_Carrega_amb_offset ng
        (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin
        (OpN_Carrega_Finita_amb_offset ng s) := by
  unfold OpN_Carrega_amb_offset
    OpN_Carrega_Finita_amb_offset
  simp only [LinearMap.sub_apply]
  rw [OpN_Carrega_intertwining]
  simp only [map_sub, map_smul]
  rfl

-- La inclusió preserva el quadrat de l'operador
-- de càrrega desplaçat.
theorem OpN_Carrega_amb_offset_sq_intertwining
    (s : Carrega_Finita) (ng : ℝ) :
    (OpN_Carrega_amb_offset ng *
      OpN_Carrega_amb_offset ng)
      (inclusio_Carrega_Lin s) =
    inclusio_Carrega_Lin
      ((OpN_Carrega_Finita_amb_offset ng *
        OpN_Carrega_Finita_amb_offset ng) s) := by
  change
    OpN_Carrega_amb_offset ng
      (OpN_Carrega_amb_offset ng
        (inclusio_Carrega_Lin s)) =
    inclusio_Carrega_Lin
      (OpN_Carrega_Finita_amb_offset ng
        (OpN_Carrega_Finita_amb_offset ng s))
  rw [OpN_Carrega_amb_offset_intertwining]
  rw [OpN_Carrega_amb_offset_intertwining]

-- La inclusió preserva l'acció del terme capacitiu.
theorem OpH_Carrega_intertwining
    (s : Carrega_Finita) (Ec ng : ℝ) :
    OpH_Carrega_Base Ec ng
        (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin
        (OpH_Carrega_Finita Ec ng s) := by
  unfold OpH_Carrega_Base OpH_Carrega_Finita
  simp only [LinearMap.smul_apply]
  rw [OpN_Carrega_amb_offset_sq_intertwining]
  simp only [map_smul]

-- Intertwining de l'hamiltonià complet
-- deduït dels seus dos termes.
theorem OpH_Transmon_intertwining_components
    (s : Carrega_Finita) (Ec Ej ng : ℝ) :
    OpH_Transmon_Carrega Ec Ej ng
        (inclusio_Carrega_Lin s) =
      inclusio_Carrega_Lin
        (OpH_Transmon_Finita Ec Ej ng s) := by
  unfold OpH_Transmon_Carrega OpH_Transmon_Finita
  simp only [LinearMap.add_apply]
  rw [OpH_Carrega_intertwining]
  rw [OpH_Josephson_intertwining]
  simp

-- La inclusió lineal és injectiva.
theorem inclusio_Carrega_Lin_injective :
    Function.Injective inclusio_Carrega_Lin := by
  intro s t h
  apply inclusio_Carrega_injective
  exact congrArg (fun f => f) h

-- Subespai de les funcions de càrrega de suport finit.
noncomputable def Carrega_Finita_Imatge :
    Submodule ℂ Base_Carrega :=
  LinearMap.range inclusio_Carrega_Lin

-- Equivalència lineal entre les successions de càrrega
-- finita i la imatge de la inclusió.
noncomputable def Equiv_Carrega_Finita :
    Carrega_Finita ≃ₗ[ℂ] Carrega_Finita_Imatge :=
  LinearEquiv.ofInjective
    inclusio_Carrega_Lin
    inclusio_Carrega_Lin_injective

-- L'hamiltonià preserva el subespai de càrrega finita.
theorem OpH_Transmon_preserves_image (Ec Ej ng : ℝ) (x : Base_Carrega)
    (hx : x ∈ Carrega_Finita_Imatge) :
    OpH_Transmon_Carrega Ec Ej ng x ∈
      Carrega_Finita_Imatge := by
  change ∃ s : Carrega_Finita,
    inclusio_Carrega_Lin s = x at hx
  change ∃ s : Carrega_Finita,
    inclusio_Carrega_Lin s =
      OpH_Transmon_Carrega Ec Ej ng x
  rcases hx with ⟨s, hs⟩
  rw [← hs]
  refine ⟨OpH_Transmon_Finita Ec Ej ng s, ?_⟩
  exact (OpH_Transmon_intertwining_components
    s Ec Ej ng).symm

-- Exponencial positiva de l'operador de fase
-- en la representació de càrrega.
noncomputable def OpExpPlus_Finita :
    Module.End ℂ Carrega_Finita :=
  OpShiftUp_Finita

-- Exponencial negativa de l'operador de fase
-- en la representació de càrrega.
noncomputable def OpExpMinus_Finita :
    Module.End ℂ Carrega_Finita :=
  OpShiftDown_Finita

-- Coseno de fase en la representació de càrrega.
noncomputable def OpCosFase_Finita :
    Module.End ℂ Carrega_Finita :=
  (1 / 2 : ℂ) •
    (OpExpPlus_Finita + OpExpMinus_Finita)

-- El terme de Josephson és exactament
-- menys Ej multiplicat pel cosinus de fase.
theorem OpH_Josephson_eq_cos (Ej : ℝ) :
    OpH_Josephson_Finita Ej = (-(Ej : ℂ)) • OpCosFase_Finita := by
  unfold OpH_Josephson_Finita
    OpCosFase_Finita
    OpExpPlus_Finita
    OpExpMinus_Finita
    OpShiftUp_Finita
    OpShiftDown_Finita
  module

-- Acció del desplaçament positiu sobre una component.
theorem OpShiftUp_Finita_apply (s : Carrega_Finita) (n : ℤ) :
    OpShiftUp_Finita s n = s (n - 1) := by
  classical
  change
    (Finsupp.sum s
      (fun a => Finsupp.single (a + 1))) n =
      s (n - 1)
  rw [Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finsupp.sum_eq_single (n - 1)]
  · simp
  · intro b hb hne
    have h : n ≠ b + 1 := by omega
    simp [h]
  · simp

-- Acció del desplaçament negatiu sobre una component.
theorem OpShiftDown_Finita_apply (s : Carrega_Finita) (n : ℤ) :
    OpShiftDown_Finita s n = s (n + 1) := by
  classical
  change
    (Finsupp.sum s
      (fun a => Finsupp.single (a - 1))) n =
      s (n + 1)
  rw [Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finsupp.sum_eq_single (n + 1)]
  · simp
  · intro b hb hne
    have h : n ≠ b - 1 := by omega
    simp [h]
  · simp

-- Acció del cosinus de fase sobre una component
-- d'un estat arbitrari de càrrega finita.
theorem OpCosFase_Finita_apply (s : Carrega_Finita) (n : ℤ) :
    OpCosFase_Finita s n = (1 / 2 : ℂ) * (s (n - 1) + s (n + 1)) := by
  unfold OpCosFase_Finita
    OpExpPlus_Finita
    OpExpMinus_Finita
  change
    ((1 / 2 : ℂ) • (OpShiftUp_Finita s + OpShiftDown_Finita s)) n =
      (1 / 2 : ℂ) * (s (n - 1) + s (n + 1))
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul]
  rw [OpShiftUp_Finita_apply]
  rw [OpShiftDown_Finita_apply]

-- Acció del terme de Josephson sobre una component
-- d'un estat arbitrari de càrrega finita.
theorem OpH_Josephson_Finita_apply (s : Carrega_Finita) (Ej : ℝ) (n : ℤ) :
    OpH_Josephson_Finita Ej s n = (-(Ej : ℂ) / 2) * (s (n - 1) + s (n + 1)) := by
  rw [OpH_Josephson_eq_cos]
  change
    ((-(Ej : ℂ)) • (OpCosFase_Finita s)) n =
      (-(Ej : ℂ) / 2) * (s (n - 1) + s (n + 1))
  rw [smul_apply]
  rw [OpCosFase_Finita_apply]
  ring

-- Desplaçar una unitat cap amunt i després
-- una unitat cap avall retorna l'estat inicial.
theorem OpShiftUp_op_ShiftDown_Finita :
    OpShiftUp_Finita * OpShiftDown_Finita = 1 := by
  apply LinearMap.ext
  intro s
  apply Finsupp.ext
  intro n
  change OpShiftUp_Finita (OpShiftDown_Finita s) n = s n
  rw [OpShiftUp_Finita_apply]
  rw [OpShiftDown_Finita_apply]
  congr 1
  omega

-- Desplaçar una unitat cap avall i després
-- una unitat cap amunt retorna l'estat inicial.
theorem OpShiftDown_op_ShiftUp_Finita :
    OpShiftDown_Finita * OpShiftUp_Finita = 1 := by
  apply LinearMap.ext
  intro s
  apply Finsupp.ext
  intro n
  change OpShiftDown_Finita (OpShiftUp_Finita s) n = s n
  rw [OpShiftDown_Finita_apply]
  rw [OpShiftUp_Finita_apply]
  congr 1
  omega

-- Els desplaçaments positiu i negatiu commuten.
theorem OpShift_commute_Finita :
    OpShiftUp_Finita * OpShiftDown_Finita =
      OpShiftDown_Finita * OpShiftUp_Finita := by
  rw [OpShiftUp_op_ShiftDown_Finita]
  rw [OpShiftDown_op_ShiftUp_Finita]

-- El cosinus de fase commuta amb el desplaçament positiu.
theorem OpCosFase_commute_ShiftUp :
    OpCosFase_Finita * OpShiftUp_Finita =
      OpShiftUp_Finita * OpCosFase_Finita := by
  unfold OpCosFase_Finita
    OpExpPlus_Finita OpExpMinus_Finita
  rw [smul_mul_assoc, mul_smul_comm]
  rw [add_mul, mul_add]
  rw [OpShift_commute_Finita]

-- El cosinus de fase commuta amb el desplaçament negatiu.
theorem OpCosFase_commute_ShiftDown :
    OpCosFase_Finita * OpShiftDown_Finita =
      OpShiftDown_Finita * OpCosFase_Finita := by
  unfold OpCosFase_Finita
    OpExpPlus_Finita OpExpMinus_Finita
  rw [smul_mul_assoc, mul_smul_comm]
  rw [add_mul, mul_add]
  rw [OpShift_commute_Finita]

-- Acció de l'operador nombre sobre una component
-- d'una successió de càrrega finita.
theorem OpN_Carrega_Finita_apply (s : Carrega_Finita) (n : ℤ) :
    OpN_Carrega_Finita s n = (n : ℂ) * s n := by
  classical
  simp [OpN_Carrega_Finita, Finsupp.onFinset]

-- Acció de l'operador de càrrega amb offset
-- sobre una component.
theorem OpN_Carrega_Finita_amb_offset_apply (s : Carrega_Finita) (ng : ℝ) (n : ℤ) :
    OpN_Carrega_Finita_amb_offset ng s n = ((n : ℂ) - (ng : ℂ)) * s n := by
  unfold OpN_Carrega_Finita_amb_offset
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  change
    OpN_Carrega_Finita s n - (ng : ℂ) * s n = ((n : ℂ) - (ng : ℂ)) * s n
  rw [OpN_Carrega_Finita_apply]
  ring

-- Acció del quadrat de l'operador de càrrega
-- amb offset sobre una component.
theorem OpN_Carrega_Finita_amb_offset_sq_apply (s : Carrega_Finita) (ng : ℝ) (n : ℤ) :
    (OpN_Carrega_Finita_amb_offset ng * OpN_Carrega_Finita_amb_offset ng) s n =
      ((n : ℂ) - (ng : ℂ))^2 * s n := by
  change
    OpN_Carrega_Finita_amb_offset ng
      (OpN_Carrega_Finita_amb_offset ng s) n = ((n : ℂ) - (ng : ℂ))^2 * s n
  rw [OpN_Carrega_Finita_amb_offset_apply]
  rw [OpN_Carrega_Finita_amb_offset_apply]
  ring

-- Acció del Hamiltonià capacitiu sobre
-- una component d'un estat arbitrari.
theorem OpH_Carrega_Finita_apply
    (s : Carrega_Finita) (Ec ng : ℝ) (n : ℤ) :
    ((4 * (Ec : ℂ)) •
      (OpN_Carrega_Finita_amb_offset ng *
       OpN_Carrega_Finita_amb_offset ng)) s n =
      4 * (Ec : ℂ) * ((n : ℂ) - (ng : ℂ)) ^ 2 * s n := by
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  change
    (4 * (Ec : ℂ)) *
      (OpN_Carrega_Finita_amb_offset ng
        (OpN_Carrega_Finita_amb_offset ng s)) n =
      4 * (Ec : ℂ) * ((n : ℂ) - (ng : ℂ)) ^ 2 * s n
  rw [OpN_Carrega_Finita_amb_offset_apply]
  rw [OpN_Carrega_Finita_amb_offset_apply]
  ring

-- Acció del Hamiltonià complet del transmon
-- sobre una component d'un estat arbitrari
-- de càrrega finita.
theorem OpH_Transmon_Finita_apply (s : Carrega_Finita) (Ec Ej ng : ℝ) (n : ℤ) :
    OpH_Transmon_Finita Ec Ej ng s n =
      (4 * (Ec : ℂ) *
        ((n : ℂ) - (ng : ℂ))^2) * s n
      -
      ((Ej : ℂ) / 2) *
        (s (n - 1) + s (n + 1)) := by
  unfold OpH_Transmon_Finita
  simp only [LinearMap.add_apply]
  change
    ((4 * (Ec : ℂ)) •
      (OpN_Carrega_Finita_amb_offset ng *
       OpN_Carrega_Finita_amb_offset ng)) s n
      + OpH_Josephson_Finita Ej s n =
      _
  rw [OpH_Carrega_Finita_apply]
  rw [OpH_Josephson_Finita_apply]
  ring

end Hamiltonia_Single

/-
Ara anem a definir un lloc de treball per als operadors. Primer definim una estructura
per als operadors bosonics, degut a que el Parell de Cooper és un bosó. Amb açò,
definim l'operador de conmutació i definimr l'operador transformat de φ i n
-/

namespace Algebra_Operadors
open Algebra_Operadors

variable (V : Type*)
variable [AddCommGroup V] [Module ℂ V]

abbrev Operador := Module.End ℂ V

structure OpsBosonics where
  a : Operador V
  aStar : Operador V

  commutation :
    a * aStar - aStar * a = 1

def conmutador {V : Type*} [AddCommGroup V] [Module ℂ V]
  (X Y : Operador V) : Operador V :=
    X * Y - Y * X

-- El commutador és antisimètric.
theorem conmutador_antisymm
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (X Y : Operador V) :
    conmutador X Y = - conmutador Y X := by
  unfold conmutador
  noncomm_ring

-- El commutador és distributiu respecte de la suma
-- en el primer argument.
theorem conmutador_add_left
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (X Y Z : Operador V) :
    conmutador (X + Y) Z =
      conmutador X Z + conmutador Y Z := by
  unfold conmutador
  noncomm_ring

-- El commutador és distributiu respecte de la suma
-- en el segon argument.
theorem conmutador_add_right
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (X Y Z : Operador V) :
    conmutador X (Y + Z) =
      conmutador X Y + conmutador X Z := by
  unfold conmutador
  noncomm_ring

theorem conmutador_smul_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (r s : ℂ)
    (X Y : Operador V) : conmutador (r • X) (s • Y) = (r * s) • conmutador X Y := by
  -- simp [conmutador, smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul]
  simp [conmutador, smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul]
  rw [mul_comm s r]
  rw [← smul_sub]

theorem coeficients_transformacio (η : ℝ) (hη : 0 < η) :
    (((2 * Real.sqrt η : ℝ) : ℂ) *
      (1 / ((4 : ℂ) * Complex.I *
        (Real.sqrt η : ℝ))) * (-2 : ℂ))
      = Complex.I := by
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  field_simp [hsqrt]
  rw [Complex.I_sq]
  push_cast
  ring

-- Traiem un escalar del primer argument del commutador.
theorem conmutador_smul_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : ℂ) (X Y : Operador V) :
    conmutador (r • X) Y =
      r • conmutador X Y := by
  simpa using
    (conmutador_smul_smul (V := V) r 1 X Y)

-- Traiem un escalar del segon argument del commutador.
theorem conmutador_smul_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : ℂ) (X Y : Operador V) :
    conmutador X (r • Y) =
      r • conmutador X Y := by
  simpa using
    (conmutador_smul_smul (V := V) 1 r X Y)

-- Identitat general per al commutador de dues
-- combinacions lineals d'operadors.
theorem conmutador_combinacions_lineals {V : Type*} [AddCommGroup V] [Module ℂ V] (α β : ℂ)
    (X Y : Operador V) :
    conmutador
      (α • X + β • Y)
      (α • X - β • Y) =
      (-(2 * α * β)) • conmutador X Y := by
  rw [sub_eq_add_neg]
  rw [conmutador_add_left]
  rw [conmutador_add_right]
  rw [conmutador_add_right]
  rw [← neg_smul β Y]
  rw [conmutador_smul_smul]
  rw [conmutador_smul_smul]
  rw [conmutador_smul_smul]
  rw [conmutador_smul_smul]
  have hXX : conmutador X X = 0 := by
    unfold conmutador
    simp
  have hYY : conmutador Y Y = 0 := by
    unfold conmutador
    simp
  rw [hXX, hYY]
  rw [conmutador_antisymm Y X]
  module

noncomputable def OpPhi {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ops : OpsBosonics V) (η : ℝ) : Operador V :=
    ((2 * Real.sqrt η : ℝ) : ℂ) • (ops.a + ops.aStar)

noncomputable def OpN_desp {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ops : OpsBosonics V) (η : ℝ) : Operador V :=
    (1 / ((4 : ℂ) * Complex.I * (Real.sqrt η : ℝ) : ℂ)) • (ops.a - ops.aStar)

theorem conmutador_suma_resta {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) :
    conmutador
      (ops.a + ops.aStar)
      (ops.aStar - ops.a)
      = (2 : ℂ) • (1 : Operador V) := by
  unfold conmutador
  have hexpand :
      (ops.a + ops.aStar) * (ops.aStar - ops.a)
        - (ops.aStar - ops.a) * (ops.a + ops.aStar)
      =
      2 • (ops.a * ops.aStar - ops.aStar * ops.a) := by
    noncomm_ring
  rw [hexpand, ops.commutation]
  norm_num [two_smul]

theorem conmutador_suma_resta_oposat
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (ops : OpsBosonics V) :
    conmutador
      (ops.a + ops.aStar)
      (ops.a - ops.aStar)
      =
    -(2 : ℂ) • (1 : Operador V) := by
  unfold conmutador
  have hexpand :
      (ops.a + ops.aStar) * (ops.a - ops.aStar)
        - (ops.a - ops.aStar) * (ops.a + ops.aStar)
      =
      -2 • (ops.a * ops.aStar - ops.aStar * ops.a) := by
    noncomm_ring
  rw [hexpand, ops.commutation]
  norm_num [two_smul]

theorem conmutador_phi_n
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    (ops : OpsBosonics V)
    (η : ℝ)
    (hη : 0 < η) :
    conmutador
      (OpPhi ops η)
      (OpN_desp ops η)
      =
    Complex.I • (1 : Operador V) := by
  rw [OpPhi, OpN_desp]
  rw [conmutador_smul_smul]
  rw [conmutador_suma_resta_oposat]
  rw [smul_smul]
  rw [coeficients_transformacio η hη]

-- Recuperem l'operador d'annihilació a partir
-- dels operadors de fase i càrrega.
theorem OpA_reconstruction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (η : ℝ) (hη : 0 < η) :
    ops.a =
      ((1 / (4 * (Real.sqrt η : ℂ)) : ℂ) •
        OpPhi ops η)
      +
      ((2 * Complex.I * (Real.sqrt η : ℂ) : ℂ) •
        OpN_desp ops η) := by
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  rw [OpPhi, OpN_desp]
  simp only [smul_smul]
  have h1R :
      (1 / (4 * Real.sqrt η)) * (2 * Real.sqrt η) =
        (1 / 2 : ℝ) := by
    field_simp [ne_of_gt (Real.sqrt_pos.2 hη)]
    <;> ring
  have h1 :
      (1 / (4 * (Real.sqrt η : ℂ))) *
        ((2 * Real.sqrt η : ℝ) : ℂ) =
        (1 / 2 : ℂ) := by
    field_simp [hsqrt]
    push_cast
    <;> ring
  have h2 :
      (2 * Complex.I * (Real.sqrt η : ℂ)) *
        (1 / (4 * Complex.I * (Real.sqrt η : ℂ))) =
        (1 / 2 : ℂ) := by
    field_simp [hsqrt]
    ring
  rw [h1, h2]
  module

-- Recuperem l'operador de creació a partir
-- dels operadors de fase i càrrega.
theorem OpAStar_reconstruction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (η : ℝ) (hη : 0 < η) :
    ops.aStar =
      ((1 / (4 * (Real.sqrt η : ℂ)) : ℂ) •
        OpPhi ops η)
      -
      ((2 * Complex.I * (Real.sqrt η : ℂ) : ℂ) •
        OpN_desp ops η) := by
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  rw [OpPhi, OpN_desp]
  simp only [smul_smul]
  have h1 :
      (1 / (4 * (Real.sqrt η : ℂ))) *
        ((2 * Real.sqrt η : ℝ) : ℂ) =
        (1 / 2 : ℂ) := by
    field_simp [hsqrt]
    push_cast
    <;> ring
  have h2 :
      (2 * Complex.I * (Real.sqrt η : ℂ)) *
        (1 / (4 * Complex.I * (Real.sqrt η : ℂ))) =
        (1 / 2 : ℂ) := by
    field_simp [hsqrt]
    ring
  rw [h1, h2]
  module

-- La relació de commutació entre fase i càrrega
-- implica la relació de commutació bosònica.
theorem OpA_commutation_of_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (η : ℝ) (hη : 0 < η) :
    conmutador (ops.a) (ops.aStar) = 1 := by
  rw [OpA_reconstruction ops η hη]
  rw [OpAStar_reconstruction ops η hη]
  let α : ℂ := 1 / (4 * (Real.sqrt η : ℂ))
  let β : ℂ := 2 * Complex.I * (Real.sqrt η : ℂ)
  change
    conmutador
      (α • OpPhi ops η + β • OpN_desp ops η)
      (α • OpPhi ops η - β • OpN_desp ops η) =
      1
  rw [conmutador_combinacions_lineals]
  rw [conmutador_phi_n ops η hη]
  have hαβ : 2 * α * β = Complex.I := by
    dsimp [α, β]
    have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
    field_simp
    <;> ring
  rw [hαβ]
  norm_num [Complex.I_mul_I, smul_smul]

-- Anem a definit els operadors modificats
-- n - ng I

noncomputable def OpN_amb_offset {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (η ng : ℝ) : Operador V :=
  OpN_desp ops η - (ng : ℂ) • (1 : Operador V)

-- H_C = 4 E_C (n - ng)^2

noncomputable def OpH_Carrega {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (Ec ng η : ℝ) : Operador V :=
  ((4 : ℂ) * (Ec : ℂ)) • (OpN_amb_offset ops η ng * OpN_amb_offset ops η ng)

-- Demostrem (n - ngI)^2 = n^2 - ng n - ng n + ng^2 I

theorem OpN_amb_offset_sq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (η ng : ℝ) :
    OpN_amb_offset ops η ng * OpN_amb_offset ops η ng =
    OpN_desp ops η * OpN_desp ops η
      - (ng : ℂ) • OpN_desp ops η
      - (ng : ℂ) • OpN_desp ops η
      + ((ng : ℂ)^2) • (1 : Operador V) := by
  unfold OpN_amb_offset
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

theorem OpH_Carrega_expanded {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
  (Ec ng η : ℝ) : OpH_Carrega ops Ec ng η =
  ((4 : ℂ) * (Ec : ℂ)) • (OpN_desp ops η * OpN_desp ops η
      - (ng : ℂ) • OpN_desp ops η
      - (ng : ℂ) • OpN_desp ops η
      + ((ng : ℂ)^2) • (1 : Operador V)) := by
  unfold OpH_Carrega
  rw [OpN_amb_offset_sq]

/-
Anem a construir el terme anharmònic. Per a això, necessitem construir el cos(φ), i ho
farem a teavés de la seua serie de taylor:
cos(φ) = sum_k (-1)^k X^(2k) / (2k)!
-/

noncomputable def OpCosPartial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X : Operador V) (N : ℕ) : Operador V :=
    ∑ k ∈ Finset.range (N + 1), (((-1 : ℂ)^k) / (Nat.factorial (2 * k) : ℂ)) • (X ^ (2 * k))

-- apliquem un truncament

noncomputable def OpCosPhiPartial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (η : ℝ) (N : ℕ) : Operador V :=
  OpCosPartial (OpPhi ops η) N

-- definim el terme de josephson

noncomputable def OpH_JosephsonPartial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (Ej η : ℝ) (N : ℕ) : Operador V :=
  (- (Ej : ℂ)) • OpCosPhiPartial ops η N

-- ara anem a definir el hamiltonià complet

-- Hamiltonià complet del transmon (aproximació truncada)

noncomputable def OpH_TransmonPartial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (Ec Ej ng η : ℝ) (N : ℕ) : Operador V :=
  OpH_Carrega ops Ec ng η + OpH_JosephsonPartial ops Ej η N

/-
Ara ja tenim escrit H^N = 4E_C(n - ngI)^2 - E_J∑_{k=0}^{N} ((-1)^k/(2k)!)ϕ^{2k}, que és una
aproximació per al nostre hamiltonià
-/

-- Anem a comprovar el cas trivial N = 0

theorem OpCosPartial_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (X : Operador V) :
    OpCosPartial X 0 = 1 := by
  simp [OpCosPartial]

-- cas N = 1

theorem OpCosPartial_one {V : Type*} [AddCommGroup V] [Module ℂ V] (X : Operador V) :
    OpCosPartial X 1 =
      (1 : Operador V) - (1 / (2 : ℂ)) • (X ^ 2) := by
      simp [OpCosPartial, Finset.sum_range_succ]
      norm_num
      abel

theorem OpCosPartial_two {V : Type*} [AddCommGroup V] [Module ℂ V] (X : Operador V) :
    OpCosPartial X 2 =
      (1 : Operador V)
      - (1 / (2 : ℂ)) • (X ^ 2)
      + (1 / (24 : ℂ)) • (X ^ 4) := by
      simp [OpCosPartial, Finset.sum_range_succ]
      norm_num
      abel

-- expressem directament els dos priers desenvolupaments en termes de a i a^dagger

theorem OpCosPhiPartial_one {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (η : ℝ) :
    OpCosPhiPartial ops η 1 =
      (1 : Operador V)
      - (1 / (2 : ℂ)) • ((OpPhi ops η) ^ 2) := by
  exact OpCosPartial_one (OpPhi ops η)


theorem OpCosPhiPartial_two {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (η : ℝ) :
    OpCosPhiPartial ops η 2 =
      (1 : Operador V)
      - (1 / (2 : ℂ)) • ((OpPhi ops η) ^ 2)
      + (1 / (24 : ℂ)) • ((OpPhi ops η) ^ 4) := by
  exact OpCosPartial_two (OpPhi ops η)

theorem OpH_TransmonPartial_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) (Ec Ej ng η : ℝ) :
    OpH_TransmonPartial ops Ec Ej ng η 1 =
      OpH_Carrega ops Ec ng η
        + (-(Ej : ℂ)) •
          ((1 : Operador V)
            - (1 / (2 : ℂ)) • ((OpPhi ops η) ^ 2)) := by
  unfold OpH_TransmonPartial OpH_JosephsonPartial OpCosPhiPartial
  rw [OpCosPartial_one]

theorem OpH_TransmonPartial_two {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (Ec Ej ng η : ℝ) :
    OpH_TransmonPartial ops Ec Ej ng η 2 =
      OpH_Carrega ops Ec ng η
        + (-(Ej : ℂ)) •
          ((1 : Operador V)
            - (1 / (2 : ℂ)) • ((OpPhi ops η) ^ 2)
            + (1 / (24 : ℂ)) • ((OpPhi ops η) ^ 4)) := by
  unfold OpH_TransmonPartial OpH_JosephsonPartial OpCosPhiPartial
  rw [OpCosPartial_two]

theorem OpPhi_sq_expanded {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (η : ℝ) : (OpPhi ops η) ^ 2 =
      ((((2 * Real.sqrt η : ℝ) : ℂ)^2) • ((ops.a + ops.aStar) ^ 2)) := by
  rw [OpPhi, smul_pow]

theorem OpPhi_fourth_expanded {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V)
    (η : ℝ) : (OpPhi ops η) ^ 4 =
      ((((2 * Real.sqrt η : ℝ) : ℂ)^4) •
        ((ops.a + ops.aStar) ^ 4)) := by
  rw [OpPhi, smul_pow]

theorem coeficient_phi_sq (η : ℝ) (hη : 0 < η) :
    (((2 * Real.sqrt η : ℝ) : ℂ)^2) = ((4 * η : ℝ) : ℂ) := by
  have hsqrt : (Real.sqrt η)^2 = η :=
    Real.sq_sqrt (le_of_lt hη)
  norm_cast
  rw [mul_pow]
  calc
    2 ^ 2 * (Real.sqrt η) ^ 2 =
        4 * ((Real.sqrt η) ^ 2) := by ring
    _ = 4 * η := by rw [hsqrt]

theorem coeficient_phi_fourth (η : ℝ) (hη : 0 < η) :
    (((2 * Real.sqrt η : ℝ) : ℂ)^4) = ((16 * η^2 : ℝ) : ℂ) := by
  have hsqrt : (Real.sqrt η)^2 = η :=
    Real.sq_sqrt (le_of_lt hη)
  norm_cast
  rw [mul_pow]
  calc
    2 ^ 4 * (Real.sqrt η) ^ 4 =
        16 * ((Real.sqrt η) ^ 2) ^ 2 := by ring
    _ = 16 * η ^ 2 := by rw [hsqrt]

-- definim el operador numero N

noncomputable def OpNumberBosonic {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) : Operador V :=
  ops.aStar * ops.a

-- i desenvolupem el quadrat

theorem OpQuadrature_sq_normal {V : Type*} [AddCommGroup V] [Module ℂ V] (ops : OpsBosonics V) :
    (ops.a + ops.aStar)^2 = ops.a * ops.a
      + ops.aStar * ops.aStar
      + (2 : ℂ) • OpNumberBosonic ops
      + (1 : Operador V) := by
  have hcomm :
      ops.a * ops.aStar = ops.aStar * ops.a + 1 := by
    calc
      ops.a * ops.aStar =
          (ops.a * ops.aStar - ops.aStar * ops.a)
            + ops.aStar * ops.a := by
              noncomm_ring
      _ = 1 + ops.aStar * ops.a := by
        rw [ops.commutation]
      _ = ops.aStar * ops.a + 1 := by
        abel
  rw [pow_two]
  rw [show
      (ops.a + ops.aStar) * (ops.a + ops.aStar) =
        ops.a * ops.a
        + ops.a * ops.aStar
        + ops.aStar * ops.a
        + ops.aStar * ops.aStar
      by noncomm_ring]
  rw [hcomm]
  unfold OpNumberBosonic
  rw [two_smul]
  abel

theorem OpNumber_comm_a {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) : conmutador (OpNumberBosonic ops) ops.a = -ops.a := by
  unfold conmutador OpNumberBosonic
  have hcomm : ops.a * ops.aStar = ops.aStar * ops.a + 1 := by
    calc
      ops.a * ops.aStar =
          (ops.a * ops.aStar - ops.aStar * ops.a)
            + ops.aStar * ops.a := by
              noncomm_ring
      _ = 1 + ops.aStar * ops.a := by
        rw [ops.commutation]
      _ = ops.aStar * ops.a + 1 := by
        abel
  calc
    ops.aStar * ops.a * ops.a -
        ops.a * (ops.aStar * ops.a)
        =
        ops.aStar * ops.a * ops.a -
          (ops.a * ops.aStar) * ops.a := by
            rw [← mul_assoc]
    _ =
        ops.aStar * ops.a * ops.a -
          (ops.aStar * ops.a + 1) * ops.a := by
            rw [hcomm]
    _ = -ops.a := by
          noncomm_ring

theorem OpNumber_comm_aStar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsBosonics V) : conmutador (OpNumberBosonic ops) ops.aStar = ops.aStar := by
  unfold conmutador OpNumberBosonic
  have hcomm : ops.a * ops.aStar = ops.aStar * ops.a + 1 := by
    calc
      ops.a * ops.aStar =
          (ops.a * ops.aStar - ops.aStar * ops.a)
            + ops.aStar * ops.a := by
              noncomm_ring
      _ = 1 + ops.aStar * ops.a := by
        rw [ops.commutation]
      _ = ops.aStar * ops.a + 1 := by
        abel
  calc
    (ops.aStar * ops.a) * ops.aStar - ops.aStar * (ops.aStar * ops.a) =
        ops.aStar * (ops.a * ops.aStar) - ops.aStar * (ops.aStar * ops.a) := by
            rw [mul_assoc]
    _ =
        ops.aStar * (ops.aStar * ops.a + 1) - ops.aStar * (ops.aStar * ops.a) := by
            rw [hcomm]
    _ = ops.aStar := by
          noncomm_ring

-- Estructura que conté únicament els operadors
-- de fase i càrrega i la seua relació de commutació.
structure OpsFaseCarrega (V : Type*) [AddCommGroup V] [Module ℂ V] where
  phi : Operador V
  n : Operador V
  commutation :
    conmutador phi n =
      Complex.I • (1 : Operador V)

-- Operador d'aniquilació construït a partir
-- dels operadors de fase i càrrega.
noncomputable def OpA_des_de_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) : Operador V :=
  ((1 / (4 * (Real.sqrt η : ℂ)) : ℂ) • ops.phi)
    +
  ((2 * Complex.I * (Real.sqrt η : ℂ) : ℂ) • ops.n)

-- Operador de creació construït a partir
-- dels operadors de fase i càrrega.
noncomputable def OpAStar_des_de_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) : Operador V :=
  ((1 / (4 * (Real.sqrt η : ℂ)) : ℂ) • ops.phi)
    -
  ((2 * Complex.I * (Real.sqrt η : ℂ) : ℂ) • ops.n)

-- La relació de commutació de fase i càrrega
-- implica la relació de commutació bosònica.
theorem OpA_commutation_from_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) (hη : 0 < η) :
    conmutador
      (OpA_des_de_phi_n ops η) (OpAStar_des_de_phi_n ops η) = 1 := by
  let α : ℂ := 1 / (4 * (Real.sqrt η : ℂ))
  let β : ℂ := 2 * Complex.I * (Real.sqrt η : ℂ)
  change
    conmutador
      (α • ops.phi + β • ops.n) (α • ops.phi - β • ops.n) = 1
  rw [conmutador_combinacions_lineals]
  rw [ops.commutation]
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  have hαβ : 2 * α * β = Complex.I := by
    dsimp [α, β]
    field_simp [hsqrt]
    <;> ring
  rw [hαβ]
  simp [smul_smul]

-- Construïm una estructura bosònica a partir
-- dels operadors de fase i càrrega.
noncomputable def OpsBosonics_des_de_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) (hη : 0 < η) :
    OpsBosonics V where
  a := OpA_des_de_phi_n ops η
  aStar := OpAStar_des_de_phi_n ops η
  commutation := by
    have h :=
      OpA_commutation_from_phi_n ops η hη
    simpa [conmutador] using h

-- Recuperem l'operador de fase original
-- després de construir els operadors bosònics.
theorem OpPhi_reconstruction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) (hη : 0 < η) :
    OpPhi
      (OpsBosonics_des_de_phi_n ops η hη)
      η =
    ops.phi := by
  unfold OpPhi
    OpsBosonics_des_de_phi_n
    OpA_des_de_phi_n
    OpAStar_des_de_phi_n
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  have hcoef :
      ((2 * Real.sqrt η : ℝ) : ℂ) *
        (1 / (4 * (Real.sqrt η : ℂ)) +
         1 / (4 * (Real.sqrt η : ℂ))) = 1 := by
    field_simp [hsqrt]
    <;> norm_num <;> ring
  simp only [smul_add, smul_sub, smul_smul]
  let a : ℂ := ↑(2 * Real.sqrt η) * (1 / (4 * (Real.sqrt η : ℂ)))
  let b : ℂ := ↑(2 * Real.sqrt η) * (2 * Complex.I * (Real.sqrt η : ℂ))
  change a • ops.phi + b • ops.n + (a • ops.phi - b • ops.n) = ops.phi
  have ha : a + a = 1 := by
    dsimp [a]
    calc
      ↑(2 * Real.sqrt η) * (1 / (4 * (Real.sqrt η : ℂ))) +
          ↑(2 * Real.sqrt η) * (1 / (4 * (Real.sqrt η : ℂ)))
          =
          ↑(2 * Real.sqrt η) *
            (1 / (4 * (Real.sqrt η : ℂ)) +
             1 / (4 * (Real.sqrt η : ℂ))) := by
              rw [← mul_add]
      _ = 1 := hcoef
  calc
    a • ops.phi + b • ops.n +
        (a • ops.phi - b • ops.n)
        = a • ops.phi + a • ops.phi := by
            abel
    _ = (a + a) • ops.phi := by
          rw [← add_smul]
    _ = ops.phi := by
          rw [ha]
          simp

-- Recuperem l'operador de càrrega original
-- després de construir els operadors bosònics.
theorem OpN_reconstruction_from_phi_n {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ops : OpsFaseCarrega V) (η : ℝ) (hη : 0 < η) :
    OpN_desp
      (OpsBosonics_des_de_phi_n ops η hη)
      η = ops.n := by
  unfold OpN_desp
    OpsBosonics_des_de_phi_n
    OpA_des_de_phi_n
    OpAStar_des_de_phi_n
  have hsqrt : (Real.sqrt η : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hη))
  simp only [smul_sub, smul_add, smul_smul]
  let a : ℂ := 1 / (4 * Complex.I * (Real.sqrt η : ℂ)) * (1 / (4 * (Real.sqrt η : ℂ)))
  let b : ℂ := 1 / (4 * Complex.I * (Real.sqrt η : ℂ)) * (2 * Complex.I * (Real.sqrt η : ℂ))
  change a • ops.phi + b • ops.n -
    (a • ops.phi - b • ops.n) = ops.n
  have hb : b + b = 1 := by
    dsimp [b]
    field_simp [hsqrt, Complex.I_ne_zero]
    <;> ring
  calc
    a • ops.phi + b • ops.n -
        (a • ops.phi - b • ops.n)
        = b • ops.n + b • ops.n := by
            abel
    _ = (b + b) • ops.n := by
          exact (add_smul b b ops.n).symm
    _ = ops.n := by
          rw [hb]
          simp

end Algebra_Operadors
