open import Data.Nat using (ℕ; suc; _≟_)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹) hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)

open import Common

open import Label.SecurityLattice


module GradualGuarantee.HeapContextPrecision {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import CastCalculus.Syntax
open import CastCalculus.HeapContext
open import Surface.Typing
open import Label.Precision
open import Type.Precision
-- open import Surface.Precision

infix 4 _⊑ˢ_

data _⊑ˢ_ : HeapContext → HeapContext → Set where
  ⊑ˢ∅ : Σ-∅ ⊑ˢ Σ-∅
  ⊑ˢcons
    : ∀ {o T T' Σ Σ'}
    → T ⊑ᵀ T'
    → Σ ⊑ˢ Σ'
    ---------------------------------
    → Σ [ o ⦂ T ] ⊑ˢ Σ' [ o ⦂ T' ]

⊑ˢ-forward
   : ∀ {Σ Σ'}
   → Σ ⊑ˢ Σ'
   → ∀ {o T}
   → o ⦂ T ∈ Σ
   ----------------------------------------
   → ∃[ T' ] o ⦂ T' ∈ Σ' × T ⊑ᵀ T'
⊑ˢ-forward (⊑ˢcons x ⊑Σ) Hereˢ = _ , Hereˢ , x
⊑ˢ-forward (⊑ˢcons x ⊑Σ) (Thereˢ x₁ o∈Σ)
  using _ , o∈Σ' , ⊑T ← ⊑ˢ-forward ⊑Σ o∈Σ
  = _ , Thereˢ x₁ o∈Σ' , ⊑T

⊑ˢ-backward
   : ∀ {Σ Σ'}
   → Σ ⊑ˢ Σ'
   → ∀ {o T'}
   → o ⦂ T' ∈ Σ'
   ----------------------------------------
   → ∃[ T ] o ⦂ T ∈ Σ × T ⊑ᵀ T'
⊑ˢ-backward (⊑ˢcons x ⊑Σ) Hereˢ = _ , Hereˢ , x
⊑ˢ-backward (⊑ˢcons x ⊑Σ) (Thereˢ x₁ o∈Σ) 
  using _ , o∈Σ' , ⊑T ← ⊑ˢ-backward ⊑Σ o∈Σ
  = _ , Thereˢ x₁ o∈Σ' , ⊑T

-- ⊑ˢ-extend
--   : ∀ {o T T' Σ Σ'}
--   → T ⊑ᵀ T'
--   → Σ ⊑ˢ Σ'
--   ---------------------------------------------
--   → Σ [ o ⦂ T ] ⊑ˢ Σ' [ o ⦂ T' ]
-- ⊑ˢ-extend ⊑T ⊑Σ = ⊑ˢcons ⊑T ⊑Σ

-- ∅⊑ˢ∅ = ?