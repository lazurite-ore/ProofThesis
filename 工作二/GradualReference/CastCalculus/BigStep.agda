open import Data.Nat using (ℕ; suc)
-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; _×_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module GradualReference.CastCalculus.BigStep
  {{𝓛 : Lattice}}
  where

open import Label.PLabel
open import Type.Type
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.Substitution
open import GradualReference.CastCalculus.SemanticAux

infix 4 _∣_∣_⇓_∣_

data _∣_∣_⇓_∣_ : Term 0 → Heap → PLabel → Value 0 → Heap → Set where

  b-val
    : ∀ {pc μ v}
    ------------------------------
    → tm-val v ∣ μ ∣ pc ⇓ v ∣ μ

  b-binary
    : ∀ {op μ μ₁ μ₂ pc t s b₁ b₂ p₁ p₂}
    → t ∣ μ ∣ pc ⇓ r-bool b₁ of p₁ ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ r-bool b₂ of p₂ ∣ μ₂
    ------------------------------------------------------------------------------------------
    → tm-binary t op s ∣ μ ∣ pc ⇓ r-bool (b₁ ⟦ op ⟧ b₂) of (p₁ ⊔ p₂) ∣ μ₂
  
  b-app
    : ∀ {pc pc₁ p μ μ₁ μ₂ μ₃} {t s : Term 0} {t₁ : Term 1} {v v₁ v₂ v₃ carg cret c T t}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂
    → v 〈 carg 〉𝐜⟶ v₁
    → pc ⊔ p 〈 c 〉c⇒ pc₁
    → t₁ [ fzero ≔ tm-val v₁ ] ∣ μ₂ ∣ pc₁ ⇓ v₂ ∣ μ₃
    → v₂ 〈 cret 〉𝐜⟶ v₃
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓ joinVP v₃ p ∣ μ₃

  b-if-true
    : ∀ {pc p μ μ₁ μ₂ t s₁ s₂ v}
    → t ∣ μ ∣ pc ⇓ r-bool true of p ∣ μ₁
    → s₁ ∣ μ₁ ∣ pc ⊔ p ⇓ v ∣ μ₂
    ----------------------------------------------------
    → tm-if t s₁ s₂ ∣ μ ∣ pc ⇓ joinVP v p ∣ μ₂
  
  b-if-false
    : ∀ {pc p μ μ₁ μ₂ t s₁ s₂ v}
    → t ∣ μ ∣ pc ⇓ r-bool false of p ∣ μ₁
    → s₂ ∣ μ₁ ∣ pc ⊔ p ⇓ v ∣ μ₂
    ----------------------------------------------------
    → tm-if t s₁ s₂ ∣ μ ∣ pc ⇓ joinVP v p ∣ μ₂
  
  b-ref
    : ∀ {pc μ μ₁ R g t r p P}
    → t ∣ μ ∣ pc ⇓ r of p ∣ μ₁
    → ⌊ pc ⌋ ≼ ⌊ p ⌋
    → let 𝐜 = (to-coe-1 (R ofᵀ g) P) in
      let o = ∥ μ₁ ∥ in
    ------------------------------------------------------------------------------------
      tm-ref (R ofᵀ g) t P ∣ μ ∣ pc ⇓ r-ptr o g 𝐜 𝐜 of 𝓁 ⊥ ∣ μ₁ [ o ↦ (r of p , p) ]

  b-deref
    : ∀ {pc μ μ₁ o p p' g' cin cout t v v₁}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁ 
    → o ↦ (v , p') ∈ μ₁
    → v 〈 cout 〉𝐜⟶ v₁
    ---------------------------------------------
    → tm-deref t ∣ μ ∣ pc ⇓ joinVP v₁ p ∣ μ₁
  
  b-assign
    : ∀ {pc p p' g' μ μ₁ μ₂ o cin cout t s v v₁ v' P}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂ 
    → o ↦ (v' , p') ∈ μ₂
    → v 〈 cin 〉𝐜⟶ v₁
    → ⌊ pc ⌋ ⋎ ⌊ p ⌋ ≼ ⌊ p' ⌋
    ------------------------------------------------------------------------
    → tm-assign t s P ∣ μ ∣ pc ⇓ r-unit of 𝓁 ⊥ ∣ μ₂ [ o ↦ (joinVP v₁ p' , p') ]
  
  b-cast
    : ∀ {pc μ μ₁ 𝐜 t v v₁}
    → t ∣ μ ∣ pc ⇓ v ∣ μ₁ 
    → v 〈 𝐜 〉𝐜⟶ v₁
    ------------------------------------
    → tm-cast t 𝐜 ∣ μ ∣ pc ⇓ v₁ ∣ μ₁

  b-let
    : ∀ {pc μ μ₁ μ₂ t s v v₁}
    → t ∣ μ ∣ pc ⇓ v ∣ μ₁ 
    → s [ fzero ≔ tm-val v ] ∣ μ₁ ∣ pc ⇓ v₁ ∣ μ₂
    ------------------------------------------------
    → tm-let t s ∣ μ ∣ pc ⇓ v₁ ∣ μ₂

infix 4 _∣_∣_⇓error_∣_

data _∣_∣_⇓error_∣_ : Term 0 → Heap → PLabel → Error → Heap → Set where
  
  e-binary-l
    : ∀ {op μ μ₁ pc t s e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ------------------------------------------------------------------------------------------
    → tm-binary t op s ∣ μ ∣ pc ⇓error e ∣ μ₁

  e-binary-r
    : ∀ {op μ μ₁ μ₂ pc t s b₁ p₁ e}
    → t ∣ μ ∣ pc ⇓ r-bool b₁ of p₁ ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓error e ∣ μ₂
    ------------------------------------------------------------------------------------------
    → tm-binary t op s ∣ μ ∣ pc ⇓error e ∣ μ₂
  
  e-app-l
    : ∀ {pc μ μ₁} {t s : Term 0} {t e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error e ∣ μ₁
  
  e-app-r
    : ∀ {pc p μ μ₁ μ₂} {t s : Term 0} {t₁ : Term 1} {carg cret c T t e}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓error e ∣ μ₂
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error e ∣ μ₂

  e-app-blame-arg
    : ∀ {pc p μ μ₁ μ₂} {t s : Term 0} {t₁ : Term 1} {v carg cret c T t P}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂
    → v 〈 carg 〉𝐜⟶blame P
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error err-blame P ∣ μ₂

  e-app-blame-pc
    : ∀ {pc p μ μ₁ μ₂} {t s : Term 0} {t₁ : Term 1} {v v₁ carg cret c T t P}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂
    → v 〈 carg 〉𝐜⟶ v₁
    → pc ⊔ p 〈 c 〉c⇒blame P
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error err-blame P ∣ μ₂

  e-app-eval-lam
    : ∀ {pc pc₁ p μ μ₁ μ₂ μ₃} {t s : Term 0} {t₁ : Term 1} {v v₁ carg cret c T t e}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂
    → v 〈 carg 〉𝐜⟶ v₁
    → pc ⊔ p 〈 c 〉c⇒ pc₁
    → t₁ [ fzero ≔ tm-val v₁ ] ∣ μ₂ ∣ pc₁ ⇓error e ∣ μ₃
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error e ∣ μ₃

  e-app-blame-ret
    : ∀ {pc pc₁ p μ μ₁ μ₂ μ₃} {t s : Term 0} {t₁ : Term 1} {v v₁ v₂ carg cret c T t P}
    → t ∣ μ ∣ pc ⇓ r-lam c T t₁ carg cret of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂
    → v 〈 carg 〉𝐜⟶ v₁
    → pc ⊔ p 〈 c 〉c⇒ pc₁
    → t₁ [ fzero ≔ tm-val v₁ ] ∣ μ₂ ∣ pc₁ ⇓ v₂ ∣ μ₃
    → v₂ 〈 cret 〉𝐜⟶blame P
    ------------------------------------------------------------------------------
    → tm-app t s ∣ μ ∣ pc ⇓error err-blame P ∣ μ₃
  
  e-if
    : ∀ {pc μ μ₁ t s₁ s₂ e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ----------------------------------------------------
    → tm-if t s₁ s₂ ∣ μ ∣ pc ⇓error e ∣ μ₁

  e-if-true
    : ∀ {pc p μ μ₁ μ₂ t s₁ s₂ e}
    → t ∣ μ ∣ pc ⇓ r-bool true of p ∣ μ₁
    → s₁ ∣ μ₁ ∣ pc ⊔ p ⇓error e ∣ μ₂
    ----------------------------------------------------
    → tm-if t s₁ s₂ ∣ μ ∣ pc ⇓error e ∣ μ₂
  
  e-if-false
    : ∀ {pc p μ μ₁ μ₂ t s₁ s₂ e}
    → t ∣ μ ∣ pc ⇓ r-bool false of p ∣ μ₁
    → s₂ ∣ μ₁ ∣ pc ⊔ p ⇓error e ∣ μ₂
    ----------------------------------------------------
    → tm-if t s₁ s₂ ∣ μ ∣ pc ⇓error e ∣ μ₂

  e-ref
    : ∀ {pc μ μ₁ T t P e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ------------------------------------------------------------------------------------
    → tm-ref T t P ∣ μ ∣ pc ⇓error e ∣ μ₁
  
  e-ref-nsu
    : ∀ {pc p  μ μ₁ T t r P}
    → t ∣ μ ∣ pc ⇓ r of p ∣ μ₁
    → ⌊ pc ⌋ ⋠ ⌊ p ⌋
    ------------------------------------------------------------------------------------
    → tm-ref T t P ∣ μ ∣ pc ⇓error err-nsu-error P ∣ μ₁
  
  e-deref
    : ∀ {pc μ μ₁ t e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁ 
    ---------------------------------------------------
    → tm-deref t ∣ μ ∣ pc ⇓error e ∣ μ₁

  e-deref-blame
    : ∀ {pc μ μ₁ o p p' g' cin cout t v P}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁ 
    → o ↦ (v , p') ∈ μ₁
    → v 〈 cout 〉𝐜⟶blame P
    ---------------------------------------------------
    → tm-deref t ∣ μ ∣ pc ⇓error err-nsu-error P ∣ μ₁
  
  e-assign-l
    : ∀ {pc μ μ₁ t s P e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ------------------------------------------------------------------------
    → tm-assign t s P ∣ μ ∣ pc ⇓error e ∣ μ₁

  e-assign-r
    : ∀ {pc p g' μ μ₁ μ₂ o cin cout t s P e}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓error e ∣ μ₂
    ------------------------------------------------------------------------
    → tm-assign t s P ∣ μ ∣ pc ⇓error e ∣ μ₂
  
  e-assign-blame
    : ∀ {pc p p' g' μ μ₁ μ₂ o cin cout t s v v' P P'}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂ 
    → o ↦ (v' , p') ∈ μ₂
    → v 〈 cin 〉𝐜⟶blame P'
    ------------------------------------------------------------------------
    → tm-assign t s P ∣ μ ∣ pc ⇓error err-blame P' ∣ μ₂

  e-assign-nsu
    : ∀ {pc p p' g' μ μ₁ μ₂ o cin cout t s v v₁ v' P}
    → t ∣ μ ∣ pc ⇓ r-ptr o g' cin cout of p ∣ μ₁
    → s ∣ μ₁ ∣ pc ⇓ v ∣ μ₂ 
    → o ↦ (v' , p') ∈ μ₂
    → v 〈 cin 〉𝐜⟶ v₁
    → ⌊ pc ⌋ ⋎ ⌊ p ⌋ ⋠ ⌊ p' ⌋
    ------------------------------------------------------------------------
    → tm-assign t s P ∣ μ ∣ pc ⇓error err-nsu-error P ∣ μ₂
  
  e-cast
    : ∀ {pc μ μ₁ 𝐜 t e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    -------------------------------------------------
    → tm-cast t 𝐜 ∣ μ ∣ pc ⇓error e ∣ μ₁
  
  e-cast-blame
    : ∀ {pc μ μ₁ 𝐜 t v P}
    → t ∣ μ ∣ pc ⇓ v ∣ μ₁ 
    → v 〈 𝐜 〉𝐜⟶blame P
    -------------------------------------------------
    → tm-cast t 𝐜 ∣ μ ∣ pc ⇓error err-blame P ∣ μ₁
  
  e-let-l
    : ∀ {pc μ μ₁ t s e}
    → t ∣ μ ∣ pc ⇓error e ∣ μ₁
    ------------------------------------------------
    → tm-let t s ∣ μ ∣ pc ⇓error e ∣ μ₁

  e-let-r
    : ∀ {pc μ μ₁ μ₂ t s v e}
    → t ∣ μ ∣ pc ⇓ v ∣ μ₁ 
    → s [ fzero ≔ tm-val v ] ∣ μ₁ ∣ pc ⇓error e ∣ μ₂
    ------------------------------------------------
    → tm-let t s ∣ μ ∣ pc ⇓error e ∣ μ₂