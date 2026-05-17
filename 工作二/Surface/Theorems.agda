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


module Surface.Theorems
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Label.Precision
open import Type.Type
open import Type.Precision
open import Type.Context
open import Type.ContextPrecision
open import Surface.Syntax
open import Surface.Typing
open import CastCalculus.Syntax
open import CastCalculus.Typing
open import CastCalculus.Heap
open import CastCalculus.HeapTyping
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.BigStep
open import CastCalculus.HeapContext
open import Noninterference.AddrCtx
open import Noninterference.HeapObservedEquiv
open import Noninterference.ObservedEquiv
open import Noninterference.Noninterference
open import GradualGuarantee.Precision
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.HeapPrecision
open import GradualGuarantee.PrecisionTyping
open import GradualGuarantee.GG1
open import GradualGuarantee.GG2
open import GradualGuarantee.GG3
open import Surface.Syntax
open import Surface.Typing
open import Surface.Compile
open import Surface.CompilePrecision
open import Surface.CompilePreservation
open import Surface.ObservedEquiv
open import Surface.Precision
open import Surface.GradualGuarantee renaming (surface-static-gradual-guarantee to sgg; surface-dynamic-gradual-guarantee to dgg)
open import Surface.Noninterference renaming (surface-noninterference to noninter)

private
  variable n : ℕ

compilation-preserves-types
  : ∀ {n} {Γ : Context n} {gc t t' T}
  → Γ ⨾ gc ⊢ t ⦂ T ↝ t'
  --------------------------------
  → Γ ⨾ gc ⊢ t ⦂ T
compilation-preserves-types = compile→typing

compile-preserve-precision
  : ∀ {n} {Γ Γ' : Context n} {gc gc' t t' ct ct' T T'}
  → Γ ⊑ᴳ Γ'
  → gc ⊑ᵍ gc'
  → t ⊑ t'
  → Γ ⨾ gc ⊢ t ⦂ T ↝ ct
  → Γ' ⨾ gc' ⊢ t' ⦂ T' ↝ ct'
  --------------------------------------------------------------
  → Γ ⨾ Γ' ∣ Σ-∅ ⨾ Σ-∅ ∣ gc ⨾ gc' ⊢ ct ⊑ ct' ⦂ T ⊑ T'
compile-preserve-precision = cpp

compilation-preserves-eqivalence
  : ∀ {ℓₒ : Label} {Γ gc} {t₁ t₂ : STerm n} {T}
  → Γ ⨾ gc ⊢ t₁ ≈[ ℓₒ ]s≈ t₂ ⦂ T
  --------------------------------
  → ∃[ s₁ ] ∃[ s₂ ]
      Γ ⨾ gc ⊢ t₁ ⦂ T ↝ s₁
    × Γ ⨾ gc ⊢ t₂ ⦂ T ↝ s₂
    × A-∅ ∣ Γ ∣ Σ-∅ ⨾ Σ-∅ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ T
compilation-preserves-eqivalence = ≈-surface→complie

surface-noninterference
  : ∀ {ℓₒ : Label} {t₁ t₂ v₁ v₂ μ₁ μ₂ pc₁ pc₂ gc} {T}
  → (≈t : ∅ ⨾ gc ⊢ t₁ ≈[ ℓₒ ]s≈ t₂ ⦂ T)
  → pc₁ ≈[ ℓₒ ]≈ᵖ pc₂ ⦂ gc
  → let ct₁ , ct₂ , _ , _ , _ = ≈-surface→complie ≈t in
    ct₁ ∣ μ-∅ ∣ pc₁ ⇓ v₁ ∣ μ₁
  → ct₂ ∣ μ-∅ ∣ pc₂ ⇓ v₂ ∣ μ₂
  --------------------------------------------------------------------
  → ∃[ A ] ∃[ Σ₁ ] ∃[ Σ₂ ]
      A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    × A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
surface-noninterference = noninter

surface-static-gradual-guarantee
  : ∀ {n} {Γ Γ' : Context n} {gc gc' t t' T}
  → Γ ⊑ᴳ Γ'
  → gc ⊑ᵍ gc'
  → t ⊑ t'
  → Γ ⨾ gc ⊢ t ⦂ T
  --------------------------------
  → ∃[ T' ] Γ' ⨾ gc' ⊢ t' ⦂ T' × T ⊑ᵀ T'
surface-static-gradual-guarantee = sgg

surface-dynamic-gradual-guarantee
  : ∀ {gc gc' t t' ct ct' T T' pc pc'}
  → t ⊑ t'
  → ⊢ pc ⊑ᵖ pc' ⦂ gc ⊑ᵍ gc'
  → ∅ ⨾ gc ⊢ t ⦂ T ↝ ct
  → ∅ ⨾ gc' ⊢ t' ⦂ T' ↝ ct'
  → (∀ {μ v}
     → ct ∣ μ-∅ ∣ pc ⇓ v ∣ μ
     ----------------------------------------
     → ∃[ Σ ] ∃[ Σ' ] ∃[ v' ] ∃[ μ' ]
           (ct' ∣ μ-∅ ∣ pc' ⇓ v' ∣ μ')
         × (Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ')
         × (∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
  × (∀ {err' μ}
     → ct' ∣ μ-∅ ∣ pc' ⇓error err' ∣ μ
     ---------------------------------------
     → ∃[ err ] ∃[ μ' ] ct ∣ μ-∅ ∣ pc ⇓error err ∣ μ')
  × (∀ {v' μ₁'}
     → ct' ∣ μ-∅ ∣ pc' ⇓ v' ∣ μ₁'
     ------------------------------------------
     → (∃[ Σ₁ ] ∃[ Σ₁' ] ∃[ v ] ∃[ μ₁ ]
          (ct ∣ μ-∅ ∣ pc ⇓ v ∣ μ₁)
        × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
        × (∅ ⨾ ∅ ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
     ⊎ (∃[ err ] ∃[ μ₁ ] ct ∣ μ-∅ ∣ pc ⇓error err ∣ μ₁))
surface-dynamic-gradual-guarantee = dgg