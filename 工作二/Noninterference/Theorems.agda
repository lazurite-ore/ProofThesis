open import Data.Nat using (ℕ; suc; _≟_)
-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹) hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
open import Relation.Nullary using (yes; no; ¬_)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module Noninterference.Theorems {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import CastCalculus.Syntax
open import CastCalculus.Typing
open import CastCalculus.Heap
open import CastCalculus.HeapContext
open import CastCalculus.HeapTyping
open import CastCalculus.SemanticAux
open import CastCalculus.BigStep
open import CastCalculus.TypeSafeAux
open import CastCalculus.Preservation
open import Noninterference.AddrCtx
open import Noninterference.ObservedEquiv
open import Noninterference.HeapObservedEquiv
open import Noninterference.NoninterferenceAux
open import Noninterference.Noninterference

private
    variable n : ℕ

private
  lemma-1
    : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ μ₁ μ₂}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    ----------------------------------------
    → (∀ {o₁ o₂}
      → (o₁ , o₂) ∈ᴱ A
      -----------------------------------------------------
      → ∃[ v₁ ] ∃[ v₂ ] ∃[ R ] ∃[ ℓ ]
          A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ R ofᵀ l ℓ
        × ℓ ≼ ℓₒ)

  lemma-2
    : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ μ₁ μ₂}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    ----------------------------------------
    → (∀ {o}
      → o ∈ᴸ A
      -----------------------------------------------------
      → ∃[ v ] ∃[ R ] ∃[ ℓ ]
          ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val v ⦂ R ofᵀ l ℓ
        × ℓ ⋠ ℓₒ)
  
  lemma-3
    : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ μ₁ μ₂}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    ----------------------------------------
    → (∀ {o}
      → o ∈ᴿ A
      -----------------------------------------------------
      → ∃[ v ] ∃[ R ] ∃[ ℓ ]
          ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val v ⦂ R ofᵀ l ℓ
        × ℓ ⋠ ℓₒ)
    
lemma-1 ≈μ o∈ᴱA
  with ≈ᵘ-applyᴱ ≈μ o∈ᴱA
... | _ , _ , _ , o₁∈Σ , o₂∈Σ , o₁∈μ , o₂∈μ , ≈v
  with ∈ᴱ→ℓ≼ℓₒ ≈μ o∈ᴱA
... | _ , _ , o₁∈Σ' , o₂∈Σ' , ℓ≼ℓₒ
  with ∈Σ-det o₁∈Σ o₁∈Σ' | ∈Σ-det o₂∈Σ o₂∈Σ'
... | refl | refl
  = _ , _ , _ , _ , ≈v , ℓ≼ℓₒ

lemma-2 ≈μ o∈ᴸA
  with ≈ᵘ-applyᴸ ≈μ o∈ᴸA
... | _ , _ , o∈Σ , o∈μ , ⊢v
  with ∈ᴸ→ℓ⋠ℓₒ ≈μ o∈ᴸA
... | _ , _ , o∈Σ' , ℓ⋠ℓₒ
  with ∈Σ-det o∈Σ o∈Σ'
... | refl
  = _ , _ , _ , ⊢v , ℓ⋠ℓₒ

lemma-3 ≈μ o∈ᴿA
  with ≈ᵘ-applyᴿ ≈μ o∈ᴿA
... | _ , _ , o∈Σ , o∈μ , ⊢v
  with ∈ᴿ→ℓ⋠ℓₒ ≈μ o∈ᴿA
... | _ , _ , o∈Σ' , ℓ⋠ℓₒ
  with ∈Σ-det o∈Σ o∈Σ'
... | refl
  = _ , _ , _ , ⊢v , ℓ⋠ℓₒ

properties-of-heap-observed-eqivalence
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ μ₁ μ₂}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  ----------------------------------------
  → (∀ {o₁ o₂}
    → (o₁ , o₂) ∈ᴱ A
    -----------------------------------------------------
    → ∃[ v₁ ] ∃[ v₂ ] ∃[ R ] ∃[ ℓ ]
        A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ R ofᵀ l ℓ
      × ℓ ≼ ℓₒ)
  ----------------------------------------
  × (∀ {o}
    → o ∈ᴸ A
    -----------------------------------------------------
    → ∃[ v ] ∃[ R ] ∃[ ℓ ]
        ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val v ⦂ R ofᵀ l ℓ
      × ℓ ⋠ ℓₒ)
  ----------------------------------------
  × (∀ {o}
    → o ∈ᴿ A
    -----------------------------------------------------
    → ∃[ v ] ∃[ R ] ∃[ ℓ ]
        ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val v ⦂ R ofᵀ l ℓ
      × ℓ ⋠ ℓₒ)
properties-of-heap-observed-eqivalence ≈μ
  = lemma-1 ≈μ , lemma-2 ≈μ , lemma-3 ≈μ

simulation-under-high-PC-labels
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc₁ gc₂ t₁ t₂ v₁ v₂ T₁ T₂ μ₁ μ₁' μ₂ μ₂' pc₁ pc₂}
  → ⌊ pc₁ ⌋ ⋠ ℓₒ
  → ⌊ pc₂ ⌋ ⋠ ℓₒ
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⊢ pc₁ ⦂ gc₁
  → ⊢ pc₂ ⦂ gc₂
  → ∅ ⨾ Σ₁ ⨾ gc₁ ⊢ t₁ ⦂ T₁
  → ∅ ⨾ Σ₂ ⨾ gc₂ ⊢ t₂ ⦂ T₂
  → t₁ ∣ μ₁ ∣ pc₁ ⇓ v₁ ∣ μ₁'
  → t₂ ∣ μ₂ ∣ pc₂ ⇓ v₂ ∣ μ₂'
  -----------------------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × Σ₂ ⊆ Σ₂'
    × ∅ ⨾ Σ₁' ⨾ gc₁ ⊢ tm-val v₁ ⦂ T₁
    × ∅ ⨾ Σ₂' ⨾ gc₂ ⊢ tm-val v₂ ⦂ T₂
    × A' ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
simulation-under-high-PC-labels = ≈ᵖ-⇓-high-pc

termination-insensitive-noninterference
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc pc₁ pc₂ T t₁ t₂ v₁ v₂ μ₁ μ₁' μ₂ μ₂'}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → pc₁ ≈[ ℓₒ ]≈ᵖ pc₂ ⦂ gc
  → t₁ ∣ μ₁ ∣ pc₁ ⇓ v₁ ∣ μ₁'
  → t₂ ∣ μ₂ ∣ pc₂ ⇓ v₂ ∣ μ₂'
  ---------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × Σ₂ ⊆ Σ₂'
    × A' ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
    × A' ∣ ∅ ∣ Σ₁' ⨾ Σ₂' ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
termination-insensitive-noninterference = tini