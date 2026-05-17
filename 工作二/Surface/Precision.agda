open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)

open import Common

open import Label.SecurityLattice


module Surface.Precision {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Surface.Syntax
open import Label.Precision
open import Type.Precision

private
  variable n : ℕ

infix 4 _⊑_

data _⊑_ : STerm n → STerm n → Set where
  ⊑-unit : ∀ {ℓ} → _⊑_ {n} (stm-unit ℓ) (stm-unit ℓ)
  ⊑-bool : ∀ {ℓ b} → _⊑_ {n} (stm-bool b ℓ) (stm-bool b ℓ)
  ⊑-lam
    : ∀ {gc gc' ℓ T T' P P'} {t t' : STerm (suc n)}
    → gc ⊑ᵍ gc'
    → T ⊑ᵀ T'
    → t ⊑ t'
    ------------------------------------------------
    → stm-lam gc T t ℓ P ⊑ stm-lam gc' T' t' ℓ P'
  ⊑-var : ∀ {x : Var n} → stm-var x ⊑ stm-var x
  ⊑-app
    : ∀ {s t s' t' : STerm n} {P P'}
    → t ⊑ t'
    → s ⊑ s'
    -------------------------------------
    → stm-app t s P ⊑ stm-app t' s' P'
  ⊑-binary
    : ∀ {s t s' t' : STerm n} {op}
    → t ⊑ t'
    → s ⊑ s'
    -------------------------------------------------
    → stm-binary t op s ⊑ stm-binary t' op s'
  ⊑-if
    : ∀ {t t' s₁ s₁' s₂ s₂' : STerm n} {P P'}
    → t ⊑ t'
    → s₁ ⊑ s₁'
    → s₂ ⊑ s₂'
    ---------------------------------------------
    → stm-if t s₁ s₂ P ⊑ stm-if t' s₁' s₂' P'
  ⊑-ref
    : ∀ {t t' : STerm n} {ℓ P P'}
    → t ⊑ t'
    ------------------------------------
    → stm-ref ℓ t P ⊑ stm-ref ℓ t' P'
  ⊑-deref
    : ∀ {t t' : STerm n}
    → t ⊑ t'
    ------------------------------------
    → stm-deref t ⊑ stm-deref t'
  ⊑-assign
    : ∀ {t t' s s' : STerm n} {P P'}
    → t ⊑ t'
    → s ⊑ s'
    ------------------------------------------
    → stm-assign t s P ⊑ stm-assign t' s' P'
  ⊑-anno
    : ∀ {t t' : STerm n} {T T'} {P}
    → t ⊑ t'
    → T ⊑ᵀ T'
    ----------------------------------------
    → stm-anno t T P ⊑ stm-anno t' T' P
  ⊑-let
    : ∀ {t t' : STerm n} {s s' : STerm (suc n)}
    → t ⊑ t'
    → s ⊑ s'
    ---------------------------------
    → stm-let t s ⊑ stm-let t' s'
