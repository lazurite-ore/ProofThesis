open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_; proj₂)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)

open import Label.SecurityLattice
open import Common

module GradualGuarantee.GradualGuarantee {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import CastCalculus.Syntax
open import Type.Context
open import Coercion.Coercion
open import Coercion.Precision
open import Label.Precision
open import Type.Precision
open import Type.ContextPrecision
open import CastCalculus.HeapContext
open import CastCalculus.Heap
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.Typing
open import CastCalculus.BigStep
open import CastCalculus.HeapTyping
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.HeapPrecision
open import GradualGuarantee.PrecisionTyping
open import GradualGuarantee.Precision
open import GradualGuarantee.GGAux
open import GradualGuarantee.GG1
open import GradualGuarantee.GG2
open import GradualGuarantee.GG3


gradual-guarantee
  : ∀ {Σ Σ' gc gc'} {t t' : Term 0} {T T' μ μ' pc pc'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ⊢ pc ⊑ᵖ pc' ⦂ gc ⊑ᵍ gc'
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  ----------------------------------------------------
  → (∀ {v μ₁}
     → t ∣ μ ∣ pc ⇓ v ∣ μ₁
     ----------------------------------------
     → ∃[ Σ₁ ] ∃[ Σ₁' ]
         Σ ⊆ Σ₁ × Σ' ⊆ Σ₁' ×
       ∃[ v' ] ∃[ μ₁' ]
           (t' ∣ μ' ∣ pc' ⇓ v' ∣ μ₁')
         × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
         × (∅ ⨾ ∅ ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
  × (∀ {err' μ₁'}
     → t' ∣ μ' ∣ pc' ⇓error err' ∣ μ₁'
     ---------------------------------------
     → ∃[ err ] ∃[ μ₁ ] t ∣ μ ∣ pc ⇓error err ∣ μ₁)
  × (∀ {v' μ₁'}
     → t' ∣ μ' ∣ pc' ⇓ v' ∣ μ₁'
     ------------------------------------------
     → (∃[ Σ₁ ] ∃[ Σ₁' ]
          Σ ⊆ Σ₁ × Σ' ⊆ Σ₁' ×
        ∃[ v ] ∃[ μ₁ ]
          (t ∣ μ ∣ pc ⇓ v ∣ μ₁)
        × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
        × (∅ ⨾ ∅ ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
     ⊎ (∃[ err ] ∃[ μ₁ ] t ∣ μ ∣ pc ⇓error err ∣ μ₁))
gradual-guarantee ⊑μ ⊑pc ⊑t
  = gg-1 ⊑μ ⊑pc ⊑t
  , gg-2 ⊑μ ⊑pc ⊑t
  , gg-3 ⊑μ ⊑pc ⊑t
