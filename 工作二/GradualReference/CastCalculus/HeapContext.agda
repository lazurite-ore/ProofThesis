open import Data.Nat using (ℕ; _≟_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≤; <⇒≢)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List
open import Data.Maybe
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; trans; sym; refl)
open import Data.List.Relation.Unary.Any using (any?; Any; here; there)

open import Label.SecurityLattice
open import Common


module GradualReference.CastCalculus.HeapContext {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type


open import Label.PLabel
open import Type.Type

HeapContext : Set
HeapContext = List (Addr × Type)

Σ-∅ : HeapContext
Σ-∅ = []

infix 4 _⦂_∈_

data _⦂_∈_ : Addr → Type → HeapContext → Set where
  Hereˢ
    : ∀ {o T Σ}
    --------------------------------------
    → o ⦂ T ∈ (o , T) ∷ Σ
  Thereˢ
    : ∀ {o o' T T' Σ}
    → o < o'
    → o ⦂ T ∈ Σ
    --------------------------------------
    → o ⦂ T ∈ (o' , T') ∷ Σ

infix 6 _[_⦂_]
  
_[_⦂_] : HeapContext → Addr → Type → HeapContext
Σ [ o ⦂ v ] = (o , v) ∷ Σ

-- new→⦂
--   : ∀ {Σ v}
--   → ∥ μ ∥ ⦂ v ∈ μ [ ∥ μ ∥ ↦ v ]
-- new→⦂ = ?

∈Σ-det
  : ∀ {o T T' Σ}
  → o ⦂ T ∈ Σ
  → o ⦂ T' ∈ Σ
  ----------------------
  → T ≡ T'
∈Σ-det {o} Hereˢ Hereˢ = refl
∈Σ-det {o} Hereˢ (Thereˢ x _) = ⊥-elim (<⇒≢ x refl)
∈Σ-det {o} (Thereˢ x _) Hereˢ = ⊥-elim (<⇒≢ x refl)
∈Σ-det {o} (Thereˢ _ T∈Σ) (Thereˢ _ T'∈Σ) = ∈Σ-det T∈Σ T'∈Σ


infix 4 _⊆_
_⊆_ : HeapContext → HeapContext → Set
Σ₁ ⊆ Σ₂ =
  ∀ {o T}
  → o ⦂ T ∈ Σ₁
  --------------------------
  → o ⦂ T ∈ Σ₂

⊆-refl : ∀ {Σ} → Σ ⊆ Σ
⊆-refl o∈Σ = o∈Σ

⊆-trans
  : ∀ {Σ₁ Σ₂ Σ₃}
  → Σ₁ ⊆ Σ₂
  → Σ₂ ⊆ Σ₃
  ------------
  → Σ₁ ⊆ Σ₃
⊆-trans Σ₁⊆Σ₂ Σ₂⊆Σ₃ o∈Σ₁ = Σ₂⊆Σ₃ (Σ₁⊆Σ₂ o∈Σ₁)