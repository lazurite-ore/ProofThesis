open import Data.Nat using (ℕ; _≟_; _<_; _≤_; z≤n; s≤s; zero; suc)
import Data.Nat.Base
open import Data.List
open import Data.Maybe
open import Data.Product using (_×_; _,_; ∃-syntax; Σ-syntax)
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≤)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module GradualReference.CastCalculus.Heap {{𝓛 : Lattice}} where

open import Label.PLabel
open import GradualReference.CastCalculus.Syntax


Heap : Set
Heap = List (Addr × Value 0 × PLabel)

∥_∥ : Heap → ℕ
∥ μ ∥ = length μ

μ-∅ : Heap
μ-∅ = []

infix 4 _↦_∈_

data _↦_∈_ : Addr → Value 0 × PLabel → Heap → Set where
  Hereᵘ
    : ∀ {o m μ}
    → o ≤ ∥ μ ∥
    --------------------------------------
    → o ↦ m ∈ (o , m) ∷ μ
  Thereᵘ
    : ∀ {o o' m m' μ}
    → o ≢ o'
    → o ↦ m ∈ μ
    --------------------------------------
    → o ↦ m ∈ (o' , m') ∷ μ

∈μ→<
  : ∀ {o m μ}
  → o ↦ m ∈ μ
  ---------------------
  → o < ∥ μ ∥
∈μ→< (Hereᵘ o≤μ) = s≤s o≤μ
∈μ→< (Thereᵘ ne o∈μ) = s≤s (<⇒≤ (∈μ→< o∈μ))

infix 6 _[_↦_]
_[_↦_] : Heap → Addr → Value 0 × PLabel → Heap
μ [ o ↦ m ] = (o , m) ∷ μ

new→↦
  : ∀ {μ m}
  → ∥ μ ∥ ↦ m ∈ μ [ ∥ μ ∥ ↦ m ]
new→↦ = Hereᵘ ≤-refl

update→↦
  : ∀ {μ o m m'}
  → o ↦ m ∈ μ
  ---------------------------
  → o ↦ m' ∈ μ [ o ↦ m' ]
update→↦ m∈μ = Hereᵘ (<⇒≤ (∈μ→< m∈μ))

∈μ-det
  : ∀ {μ o m m'}
  → o ↦ m ∈ μ
  → o ↦ m' ∈ μ
  ------------------
  → m ≡ m'
∈μ-det (Hereᵘ _) (Hereᵘ _) = refl
∈μ-det (Hereᵘ _) (Thereᵘ ne _) = ⊥-elim (ne refl)
∈μ-det (Thereᵘ ne _) (Hereᵘ _) = ⊥-elim (ne refl)
∈μ-det (Thereᵘ _ m∈μ) (Thereᵘ _ m'∈μ) = ∈μ-det m∈μ m'∈μ