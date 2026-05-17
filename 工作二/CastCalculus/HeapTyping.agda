open import Data.Nat using (ℕ; _≟_; _<_)
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≤; <⇒≢)
open import Data.Product using (_×_; ∃-syntax; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (trans; sym; refl; _≡_; ≢-sym)

open import Label.SecurityLattice
open import Common

module CastCalculus.HeapTyping
  {{𝓛 : Lattice}}
  where

open import Type.Type
open import Type.Context
open import Label.PLabel
open import CastCalculus.Syntax
open import CastCalculus.HeapContext
open import CastCalculus.Heap
open import CastCalculus.Typing

infix 4 _⊢_

_⊢_ : HeapContext → Heap → Set
Σ ⊢ μ = ∀ {o T}
  → o ⦂ T ∈ Σ
  → (∃[ v ]
      o ↦ v ∈ μ
    × ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val v ⦂ T)
 
∅⊢∅ : Σ-∅ ⊢ μ-∅
∅⊢∅ ()

⊢μ-update
  : ∀ {Σ o T μ v v'}
  → ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val v' ⦂ T
  → Σ ⊢ μ
  → o ⦂ T ∈ Σ
  → o ↦ v ∈ μ
  --------------------------------------------------
  → Σ ⊢ μ [ o ↦ v' ]
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ {o'} o'∈Σ with o' ≟ o
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ {o'} o'∈Σ | yes refl
  using _ , v'∈μ , _ ← ⊢μ o'∈Σ
  with ∈Σ-det o∈Σ o'∈Σ | ∈μ-det o∈μ v'∈μ
... | refl | refl
  = _ , update→↦ v'∈μ , ⊢v
⊢μ-update {o = o} _ ⊢μ _ _ {o'} o'∈Σ | no neq
  using _ , v'∈μ , ⊢v' ← ⊢μ o'∈Σ
  = _ , Thereᵘ neq v'∈μ , ⊢v'

AddrLargerThanΣ
  : (o : Addr) (Σ : HeapContext) → Set
AddrLargerThanΣ o Σ
  = ∀ {o' T}
    → o' ⦂ T ∈ Σ
    → o' < o

⊢μ→Σ<μ
  : ∀ {Σ μ}
  → Σ ⊢ μ
  -----------------------------
  → AddrLargerThanΣ ∥ μ ∥ Σ
⊢μ→Σ<μ ⊢μ {T = _ ofᵀ _} o∈Σ
  using _ , o∈μ , _ ← ⊢μ o∈Σ = ∈μ→< o∈μ

⊆-new
  : ∀ {Σ μ T}
  → Σ ⊢ μ
  -----------------------------
  → Σ ⊆ (Σ [ ∥ μ ∥ ⦂ T ])
⊆-new ⊢μ o∈Σ = Thereˢ (⊢μ→Σ<μ ⊢μ o∈Σ) o∈Σ

⊢μ-new
  : ∀ {Σ v T μ}
  → ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val v ⦂ T
  → Σ ⊢ μ
  ---------------------------------------------------
  → Σ [ ∥ μ ∥ ⦂ T ] ⊢ μ [ ∥ μ ∥ ↦ v ]
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] with o ≟ ∥ μ ∥
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | yes refl
  with ∈Σ-det o∈Σ[T] Hereˢ
... | refl
  = _ , new→↦ , relax-Σ ⊢v (⊆-new ⊢μ)
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | no neq
  with o∈Σ[T]
... | Hereˢ = ⊥-elim (neq refl)
... | Thereˢ <₁ o∈Σ
  using _ , o∈μ , ⊢v ← ⊢μ o∈Σ
  = _ , Thereᵘ (<⇒≢ <₁) o∈μ , relax-Σ ⊢v (⊆-new ⊢μ)