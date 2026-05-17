open import Data.Nat using (ℕ; suc)
open import Data.Maybe
open import Data.Vec
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin; punchOut) renaming (zero to fzero; suc to fsuc; _≟_ to _≟ᶠ_)
open import Data.Product using (∃-syntax; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Label.SecurityLattice

module GradualReference.Surface.Typing {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import GradualReference.Surface.Syntax

private
  variable n : ℕ

infix 4 _⨾_⊢_⦂_

data _⨾_⊢_⦂_ : Context n → GLabel → STerm n → Type → Set where
  
  st-var
    : ∀ {Γ : Context n} {gc x T}
    → Γ ∋ x ⦂ T
    ---------------------------------
    → Γ ⨾ gc ⊢ stm-var x ⦂ T
  
  st-bool
    : ∀ {Γ : Context n} {gc b ℓ}
    -----------------------------------------
    → Γ ⨾ gc ⊢ stm-bool b ℓ ⦂ Bool ofᵀ l ℓ
  
  st-unit
    : ∀ {Γ : Context n} {gc ℓ}
    ---------------------------------------
    → Γ ⨾ gc ⊢ stm-unit ℓ ⦂ Unit ofᵀ l ℓ

  st-lam
    : ∀ {Γ : Context n} {gc gc' S T t ℓ P}
    → Γ ⸴ S ⨾ gc' ⊢ t ⦂ T
    -------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-lam gc' S t ℓ P ⦂ S -[ gc' ]→ T ofᵀ l ℓ

  st-binary
    : ∀ {Γ : Context n} {gc t s op g g'}
    → Γ ⨾ gc ⊢ t ⦂ Bool ofᵀ g
    → Γ ⨾ gc ⊢ s ⦂ Bool ofᵀ g'
    ---------------------------------------------------
    → Γ ⨾ gc ⊢ stm-binary t op s ⦂ Bool ofᵀ g ̃⋎ g'

  st-app
    : ∀ {Γ : Context n} {gc gc' g t s T S S' P}
    → Γ ⨾ gc ⊢ t ⦂ S' -[ gc' ]→ T ofᵀ g
    → Γ ⨾ gc ⊢ s ⦂ S
    → S ≾ᵀ S'
    → g ≾ gc'
    → gc ≾ gc'
    -------------------------------------------
    → Γ ⨾ gc ⊢ stm-app t s P ⦂ joinTG T g

  st-if
    : ∀ {Γ : Context n} {gc t s₁ s₂ g S S₁ S₂ P}
    → Γ ⨾ gc ⊢ t ⦂ Bool ofᵀ g
    → Γ ⨾ gc ̃⋎ g ⊢ s₁ ⦂ S₁
    → Γ ⨾ gc ̃⋎ g ⊢ s₂ ⦂ S₂
    → S₁ ⋎ᵀ S₂ ≡ just S
    ------------------------------------------------
    → Γ ⨾ gc ⊢ stm-if t s₁ s₂ P ⦂ joinTG S g
  
  st-assign
    : ∀ {Γ : Context n} {gc t s g g' R S P}
    → Γ ⨾ gc ⊢ t ⦂ Ref (R ofᵀ g) ofᵀ g'
    → Γ ⨾ gc ⊢ s ⦂ S
    → S ≾ᵀ R ofᵀ g
    → g' ≾ g
    → gc ≾ g
    ---------------------------------------------------
    → Γ ⨾ gc ⊢ stm-assign t s P ⦂ Unit ofᵀ l ⊥
  
  st-ref
    : ∀ {Γ : Context n} {gc g R t P}
    → Γ ⨾ gc ⊢ t ⦂ R ofᵀ g
    → gc ≾ g
    ---------------------------------------------------
    → Γ ⨾ gc ⊢ stm-ref t P ⦂ Ref (R ofᵀ g) ofᵀ l ⊥

  st-deref
    : ∀ {Γ : Context n} {gc t T g}
    → Γ ⨾ gc ⊢ t ⦂ Ref T ofᵀ g
    ---------------------------------------------------
    → Γ ⨾ gc ⊢ stm-deref t ⦂ joinTG T g

  st-anno
    : ∀ {Γ : Context n} {gc s S T P}
    → Γ ⨾ gc ⊢ s ⦂ S
    → S ≾ᵀ T
    ----------------------------------------
    → Γ ⨾ gc ⊢ stm-anno s T P ⦂ T

  st-let
    : ∀ {Γ : Context n} {gc t s T S}
    → Γ ⨾ gc ⊢ t ⦂ T
    → Γ ⸴ T ⨾ gc ⊢ s ⦂ S
    -------------------------------------------
    → Γ ⨾ gc ⊢ stm-let t s ⦂ S