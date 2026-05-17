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

module GradualReference.CastCalculus.HeapTyping
  {{𝓛 : Lattice}}
  where

open import Type.Type
open import Type.Context
open import Label.PLabel
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.Typing

infix 4 _⊢_

_⊢_ : HeapContext → Heap → Set
Σ ⊢ μ = ∀ {o R g}
  → o ⦂ R ofᵀ g ∈ Σ
  → (∃[ r ] ∃[ p ] ∃[ p' ]
      ⊢ p' ⦂ g
    × ⌊ p' ⌋ ≼ ⌊ p ⌋
    × o ↦ (r of p , p') ∈ μ
    × ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ R ofᵀ g)
 
∅⊢∅ : Σ-∅ ⊢ μ-∅
∅⊢∅ ()

⊢μ→⊢p
  : ∀ {Σ μ o R g v p}
  → Σ ⊢ μ
  → o ⦂ R ofᵀ g ∈ Σ
  → o ↦ (v , p) ∈ μ
  -------------------------
  → ⊢ p ⦂ g
⊢μ→⊢p ⊢μ o∈Σ p∈μ
  using _ , _ , _ , ⊢p , _ , p∈μ' , _ ← ⊢μ o∈Σ
  with ∈μ-det p∈μ p∈μ'
... | refl
  = ⊢p

⊢μ-update
  : ∀ {Σ r o R p p' g μ v}
  → ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ R ofᵀ g
  → Σ ⊢ μ
  → o ⦂ R ofᵀ g ∈ Σ
  → o ↦ (v , p') ∈ μ
  → ⌊ p' ⌋ ≼ ⌊ p ⌋
  --------------------------------------------------
  → Σ ⊢ μ [ o ↦ (r of p , p') ]
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ p≼p' {o'} o'∈Σ with o' ≟ o
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ p≼p' {o'} o'∈Σ | yes refl
  using _ , _ , _ , ⊢p' , _ , v'∈μ , _ ← ⊢μ o'∈Σ
  with ∈Σ-det o∈Σ o'∈Σ | ∈μ-det o∈μ v'∈μ
... | refl | refl
  = _ , _ , _ , ⊢p' , p≼p' , update→↦ v'∈μ , ⊢v
⊢μ-update {o = o} _ ⊢μ _ _ _ {o'} o'∈Σ | no neq
  using _ , _ , _ , ⊢p' , p≼p' , v'∈μ , ⊢v' ← ⊢μ o'∈Σ
  = _ , _ , _ , ⊢p' , p≼p' , Thereᵘ neq v'∈μ , ⊢v'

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
  using _ , _ , _ , _ , _ , o∈μ , _ ← ⊢μ o∈Σ = ∈μ→< o∈μ

⊆-new
  : ∀ {Σ μ T}
  → Σ ⊢ μ
  -----------------------------
  → Σ ⊆ (Σ [ ∥ μ ∥ ⦂ T ])
⊆-new ⊢μ o∈Σ = Thereˢ (⊢μ→Σ<μ ⊢μ o∈Σ) o∈Σ

⊢μ-new
  : ∀ {Σ r p R g μ}
  → ∅ ⨾ Σ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ R ofᵀ g
  → Σ ⊢ μ
  ---------------------------------------------------
  → Σ [ ∥ μ ∥ ⦂ R ofᵀ g ] ⊢ μ [ ∥ μ ∥ ↦ (r of p , p) ]
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] with o ≟ ∥ μ ∥
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | yes refl
  with ∈Σ-det o∈Σ[T] Hereˢ
... | refl
  = _ , _ , _ , ⊢value⇒⊢p ⊢v , ≼-refl , new→↦ , relax-Σ ⊢v (⊆-new ⊢μ)
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | no neq
  with o∈Σ[T]
... | Hereˢ = ⊥-elim (neq refl)
... | Thereˢ <₁ o∈Σ
  using _ , _ , _ , ⊢p , p≼p' , o∈μ , ⊢v ← ⊢μ o∈Σ
  = _ , _ , _ , ⊢p , p≼p' , Thereᵘ (<⇒≢ <₁) o∈μ , relax-Σ ⊢v (⊆-new ⊢μ)