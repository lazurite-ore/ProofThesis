open import Data.Nat using (ℕ; suc; _≟_)
open import Data.Nat.Properties using (≤-reflexive; <-irrefl; <⇒≢ ; <⇒≤)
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

open import Label.SecurityLattice

module GradualGuarantee.HeapPrecision {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import CastCalculus.Syntax
open import Type.Context
open import CastCalculus.Heap
open import CastCalculus.HeapContext
open import Label.Precision
open import Type.Precision
open import Type.ContextPrecision
open import CastCalculus.HeapTyping
open import GradualGuarantee.PrecisionTyping
open import GradualGuarantee.Precision
open import GradualGuarantee.HeapContextPrecision

private
  variable n : ℕ

infix 4 _⨾_⊢_⊑ᵘ_


data _⨾_⊢_⊑ᵘ_ : ∀ (Σ Σ' : HeapContext) (μ μ' : Heap) → Set where
  ⊑ᵘ∅ : Σ-∅ ⨾ Σ-∅ ⊢ μ-∅ ⊑ᵘ μ-∅
  ⊑ᵘnew
    : ∀ {Σ Σ' μ μ' v v' T T'}
    → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
    → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
    → let o = ∥ μ ∥ in
      let o' = ∥ μ' ∥ in
    -------------------------------------------------------------------------------------
      Σ [ o ⦂ T ] ⨾ Σ' [ o' ⦂ T' ] ⊢ μ [ o ↦ v ] ⊑ᵘ μ' [ o' ↦ v' ]
  ⊑ᵘupdate
    : ∀ {Σ Σ' μ μ' v v' v₁ v₁' T T' o}
    → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
    → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v₁ ⊑ᵛ v₁' ⦂ T ⊑ T'
    → o ⦂ T ∈ Σ
    → o ⦂ T' ∈ Σ'
    → o ↦ v ∈ μ
    → o ↦ v' ∈ μ'
    -------------------------------------------------------------------------------------
    → Σ ⨾ Σ' ⊢ μ [ o ↦ v₁ ] ⊑ᵘ μ' [ o ↦ v₁' ]

⊑μ→len≡
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → ∥ μ ∥ ≡ ∥ μ' ∥
⊑μ→len≡ ⊑ᵘ∅ = refl
⊑μ→len≡ (⊑ᵘnew ⊑μ _) rewrite ⊑μ→len≡ ⊑μ = refl
⊑μ→len≡ (⊑ᵘupdate ⊑μ _ _ _ _ _) rewrite ⊑μ→len≡ ⊑μ = refl

⊑μ→⊑Σ
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → Σ ⊑ˢ Σ'
⊑μ→⊑Σ ⊑ᵘ∅ = ⊑ˢ∅
⊑μ→⊑Σ (⊑ᵘnew ⊑μ ⊑v) rewrite ⊑μ→len≡ ⊑μ = ⊑ˢcons (proj₂ (proj₂ (⊑v→⊢v ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ) ⊑v))) (⊑μ→⊑Σ ⊑μ)
⊑μ→⊑Σ (⊑ᵘupdate ⊑μ _ _ _ _ _) = ⊑μ→⊑Σ ⊑μ

⊑μ→⊢μ
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → Σ ⊢ μ × Σ' ⊢ μ'
⊑μ→⊢μ ⊑ᵘ∅ = (λ ()) , (λ ())
⊑μ→⊢μ (⊑ᵘnew ⊑μ ⊑v)
  using ⊢v , ⊢v' , ⊑T ← ⊑v→⊢v ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ) ⊑v
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  = ⊢μ-new ⊢v ⊢μ , ⊢μ-new ⊢v' ⊢μ'
⊑μ→⊢μ (⊑ᵘupdate ⊑μ ⊑v o∈Σ o∈Σ' o∈μ o∈μ')
  using ⊢v , ⊢v' , ⊑T ← ⊑v→⊢v ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ) ⊑v
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  = ⊢μ-update ⊢v ⊢μ o∈Σ o∈μ , ⊢μ-update ⊢v' ⊢μ' o∈Σ' o∈μ'

⊑ᵘ-apply
  : ∀ {o T T' Σ Σ' μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → o ⦂ T ∈ Σ
  → o ⦂ T' ∈ Σ'
  ------------------------------------
  → ∃[ v ] ∃[ v' ]
        o ↦ v ∈ μ
      × o ↦ v' ∈ μ'
      × (∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T')
⊑ᵘ-apply {o} {T} {T'} (⊑ᵘnew {Σ} {Σ'} {μ} {μ'} ⊑μ ⊑v) Hereˢ o∈Σ'
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ 
  rewrite ⊑μ→len≡ ⊑μ
  with o∈Σ'
... | Hereˢ
  = _ , _ , Hereᵘ (≤-reflexive (sym (⊑μ→len≡ ⊑μ))) , Hereᵘ (≤-reflexive refl)
  , ⊑ᵛ-relax ⊆₁ ⊆₂ ⊑v
  where
    ⊆₁ : Σ ⊆ Σ [ ∥ μ' ∥ ⦂ T ]
    ⊆₁ rewrite sym (⊑μ→len≡ ⊑μ) = ⊆-new ⊢μ

    ⊆₂ : Σ' ⊆ Σ' [ ∥ μ' ∥ ⦂ T' ]
    ⊆₂ = ⊆-new ⊢μ'
... | Thereˢ <₁ _ = ⊥-elim (<-irrefl refl <₁)
⊑ᵘ-apply (⊑ᵘnew ⊑μ ⊑v) (Thereˢ <₁ o∈Σ) Hereˢ rewrite ⊑μ→len≡ ⊑μ = ⊥-elim (<-irrefl refl <₁)
⊑ᵘ-apply (⊑ᵘnew ⊑μ ⊑v) (Thereˢ <₁ o∈Σ) (Thereˢ <₂ o∈Σ')
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  using _ , _ , o∈μ , o∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  = _ , _ , Thereᵘ (<⇒≢  <₁) o∈μ , Thereᵘ (<⇒≢ <₂) o∈μ'
  , ⊑ᵛ-relax (⊆-new ⊢μ) (⊆-new ⊢μ') ⊑v
⊑ᵘ-apply {o'} (⊑ᵘupdate {o = o} ⊑μ ⊑v o∈Σ₁ o∈Σ₁' o∈μ o∈μ') o∈Σ o∈Σ' with o' ≟ o
... | no ne
  using _ , _ , o∈μ , o∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  = _ , _ , Thereᵘ ne o∈μ , Thereᵘ ne o∈μ' , ⊑v
... | yes refl
  with ∈Σ-det o∈Σ₁ o∈Σ | ∈Σ-det o∈Σ₁' o∈Σ'
... | refl | refl
  = _ , _ , Hereᵘ (<⇒≤ (∈μ→< o∈μ)) , Hereᵘ (<⇒≤ (∈μ→< o∈μ')) , ⊑v