open import Data.Bool renaming (Bool to 𝔹) hiding (_<_; _≤_; _≟_)
open import Data.Nat using (ℕ; suc; _≟_; _+_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≢; <⇒≤; <-irrefl)
open import Data.Empty using (⊥-elim)
open import Data.List
open import Data.Product using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
-- open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; ≢-sym; refl; sym)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common


module GradualReference.Noninterference.HeapObservedEquiv
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.HeapTyping
open import GradualReference.Noninterference.AddrCtx
open import GradualReference.Noninterference.ObservedEquiv

private
    variable n : ℕ


infix 4 _∣_⨾_⊢_≈[_]≈ᵘ_

data _∣_⨾_⊢_≈[_]≈ᵘ_ : AddrCtx → HeapContext → HeapContext → Heap → Label → Heap → Set where
  ≈ᵘ-∅ : ∀ {ℓₒ} → A-∅ ∣ Σ-∅ ⨾ Σ-∅ ⊢ μ-∅ ≈[ ℓₒ ]≈ᵘ μ-∅
  ≈ᵘ-new-eq
    : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {T r₁ r₂ p}
    → ⌊ p ⌋ ≼ ℓₒ
    → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of p ≈[ ℓₒ ]≈ᵛ r₂ of p ⦂ T
    → let o₁ = ∥ μ₁ ∥ in
      let o₂ = ∥ μ₂ ∥ in
    -------------------------------------------------------------------------------------------------------------------
      (o₁ , o₂) ∷ᴱ A ∣ Σ₁ [ o₁ ⦂ T ] ⨾ Σ₂ [ o₂ ⦂ T ] ⊢ μ₁ [ o₁ ↦ (r₁ of p , p) ] ≈[ ℓₒ ]≈ᵘ μ₂ [ o₂ ↦ (r₂ of p , p) ]
  ≈ᵘ-new-l
    : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {r p T}
    → ⌊ p ⌋ ⋠ ℓₒ
    → ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
    → let o₁ = ∥ μ₁ ∥ in
    ---------------------------------------------------------------
      o₁ ∷ᴸ A ∣ Σ₁ [ o₁ ⦂ T ] ⨾ Σ₂ ⊢ μ₁ [ o₁ ↦ (r of p , p) ] ≈[ ℓₒ ]≈ᵘ μ₂
  ≈ᵘ-new-r
    : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {r p T}
    → ⌊ p ⌋ ⋠ ℓₒ
    → ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
    → let o₂ = ∥ μ₂ ∥ in
    --------------------------------------------------------------
      o₂ ∷ᴿ A ∣ Σ₁ ⨾ Σ₂ [ o₂ ⦂ T ] ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂ [ o₂ ↦ (r of p , p) ]
  ≈ᵘ-update-eq
    : ∀ {A Σ₁ Σ₂} {μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {o₁ o₂ v₁ v₂ r₁ r₂ p₁ p₂ p' T}
    → ⌊ p' ⌋ ≼ ⌊ p₁ ⌋
    → ⌊ p' ⌋ ≼ ⌊ p₂ ⌋
    → (o₁ , o₂) ∈ᴱ A
    → o₁ ⦂ T ∈ Σ₁
    → o₂ ⦂ T ∈ Σ₂
    → o₁ ↦ (v₁ , p') ∈ μ₁
    → o₂ ↦ (v₂ , p') ∈ μ₂
    → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of p₁ ≈[ ℓₒ ]≈ᵛ r₂ of p₂ ⦂ T
    ------------------------------------------------------------
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ [ o₁ ↦ (r₁ of p₁ , p') ] ≈[ ℓₒ ]≈ᵘ μ₂ [ o₂ ↦ (r₂ of p₂ , p') ]
  ≈ᵘ-update-l
    : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {o r v p p' T}
    → ⌊ p' ⌋ ≼ ⌊ p ⌋
    → o ∈ᴸ A
    → o ⦂ T ∈ Σ₁
    → o ↦ (v , p') ∈ μ₁
    → ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
    --------------------------------------------------
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ [ o ↦ (r of p , p') ] ≈[ ℓₒ ]≈ᵘ μ₂
  ≈ᵘ-update-r
    : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
    → ∀ {o r v p p' T}
    → ⌊ p' ⌋ ≼ ⌊ p ⌋
    → o ∈ᴿ A
    → o ⦂ T ∈ Σ₂
    → o ↦ (v , p') ∈ μ₂
    → ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
    ------------------------------------------------------
    → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂ [ o ↦ (r of p , p') ]

∈ᴱ→p≼ℓₒ
  : ∀ {A ℓₒ Σ₁ Σ₂ μ₁ μ₂ o₁ o₂ v₁ v₂ p}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → (o₁ , o₂) ∈ᴱ A
  → o₁ ↦ (v₁ , p) ∈ μ₁
  → o₂ ↦ (v₂ , p) ∈ μ₂
  ---------------------------------------
  → ⌊ p ⌋ ≼ ℓₒ
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) Hereᴱ (Hereᵘ x₂) (Hereᵘ x₃) = x
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) Hereᴱ (Hereᵘ x₂) (Thereᵘ x₃ o₂∈μ) = ⊥-elim (x₃ refl)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) Hereᴱ (Thereᵘ x₂ o₁∈μ) _ = ⊥-elim (x₂ refl)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴱ-eq x₂ x₃ o∈A) (Hereᵘ x₄) o₂∈μ = ⊥-elim (<-irrefl refl x₂)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴱ-eq x₂ x₃ o∈A) (Thereᵘ x₄ o₁∈μ) (Hereᵘ x₅) = ⊥-elim (<-irrefl refl x₃)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴱ-eq x₂ x₃ o∈A) (Thereᵘ x₄ o₁∈μ) (Thereᵘ x₅ o₂∈μ) = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-new-l ≈μ x x₁) (Thereᴱ-l x₃ o∈A) (Hereᵘ x₂) o₂∈μ = ⊥-elim (<-irrefl refl x₃)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-l ≈μ x x₁) (Thereᴱ-l x₃ o∈A) (Thereᵘ x₂ o₁∈μ) o₂∈μ = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-new-r ≈μ x x₁) (Thereᴱ-r x₂ o∈A) o₁∈μ (Hereᵘ x₃) = ⊥-elim (<-irrefl refl x₂)
∈ᴱ→p≼ℓₒ (≈ᵘ-new-r ≈μ x x₁) (Thereᴱ-r x₂ o∈A) o₁∈μ (Thereᵘ x₃ o₂∈μ) = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Hereᵘ x₆) o₂∈μ = ∈ᴱ→p≼ℓₒ ≈μ x x₃ x₄
∈ᴱ→p≼ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Thereᵘ x₆ o₁∈μ) (Hereᵘ x₇) = ∈ᴱ→p≼ℓₒ ≈μ x x₃ x₄
∈ᴱ→p≼ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Thereᵘ x₆ o₁∈μ) (Thereᵘ x₇ o₂∈μ) = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) o∈A (Hereᵘ x₅) o₂∈μ = ∈ᴱ→p≼ℓₒ ≈μ o∈A x₂ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) o∈A (Thereᵘ x₅ o₁∈μ) o₂∈μ = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
∈ᴱ→p≼ℓₒ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) o∈A o₁∈μ (Hereᵘ x₅) = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ x₂
∈ᴱ→p≼ℓₒ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) o∈A o₁∈μ (Thereᵘ x₅ o₂∈μ) = ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ


∈ᴸ→p⋠ℓₒ
  : ∀ {A ℓₒ Σ₁ Σ₂ μ₁ μ₂ o v p}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → o ∈ᴸ A
  → o ↦ (v , p) ∈ μ₁
  ---------------------------------------
  → ⌊ p ⌋ ⋠ ℓₒ
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴸ-eq x₂ o∈A) (Hereᵘ x₃) = ⊥-elim (<-irrefl refl x₂)
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴸ-eq x₂ o∈A) (Thereᵘ x₃ o∈μ) = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-l ≈μ x x₁) Hereᴸ (Hereᵘ x₂) = x
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-l ≈μ x x₁) Hereᴸ (Thereᵘ x₂ o∈μ) = ⊥-elim (x₂ refl)
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-l ≈μ x x₁) (Thereᴸ-l x₂ o∈A) (Hereᵘ x₃) = x
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-l ≈μ x x₁) (Thereᴸ-l x₂ o∈A) (Thereᵘ x₃ o∈μ) = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴸ→p⋠ℓₒ (≈ᵘ-new-r ≈μ x x₁) (Thereᴸ-r o∈A) o∈μ = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴸ→p⋠ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Hereᵘ x₆) = ∈ᴸ→p⋠ℓₒ ≈μ o∈A x₃
∈ᴸ→p⋠ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Thereᵘ x₆ o∈μ) = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴸ→p⋠ℓₒ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) o∈A (Hereᵘ x₄) = ∈ᴸ→p⋠ℓₒ ≈μ x x₂
∈ᴸ→p⋠ℓₒ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) o∈A (Thereᵘ x₄ o∈μ) = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴸ→p⋠ℓₒ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) o∈A o∈μ = ∈ᴸ→p⋠ℓₒ ≈μ o∈A o∈μ

∈ᴿ→p⋠ℓₒ
  : ∀ {A ℓₒ Σ₁ Σ₂ μ₁ μ₂ o v p}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → o ∈ᴿ A
  → o ↦ (v , p) ∈ μ₂
  ---------------------------------------
  → ⌊ p ⌋ ⋠ ℓₒ
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴿ-eq x₂ o∈A) (Hereᵘ x₃) = ⊥-elim (<-irrefl refl x₂)
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴿ-eq x₂ o∈A) (Thereᵘ x₃ o∈μ) = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-l ≈μ x x₁) (Thereᴿ-l o∈A) o∈μ = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-r ≈μ x x₁) Hereᴿ (Hereᵘ x₂) = x
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-r ≈μ x x₁) Hereᴿ (Thereᵘ x₂ o∈μ) = ⊥-elim (x₂ refl)
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-r ≈μ x x₁) (Thereᴿ-r x₂ o∈A) (Hereᵘ x₃) = x
∈ᴿ→p⋠ℓₒ (≈ᵘ-new-r ≈μ x x₁) (Thereᴿ-r x₂ o∈A) (Thereᵘ x₃ o∈μ) = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴿ→p⋠ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Hereᵘ x₆) = ∈ᴿ→p⋠ℓₒ ≈μ o∈A x₄
∈ᴿ→p⋠ℓₒ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) o∈A (Thereᵘ x₆ o∈μ) = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴿ→p⋠ℓₒ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) o∈A o∈μ = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ
∈ᴿ→p⋠ℓₒ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) o∈A (Hereᵘ x₄) = ∈ᴿ→p⋠ℓₒ ≈μ x x₂
∈ᴿ→p⋠ℓₒ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) o∈A (Thereᵘ x₄ o∈μ) = ∈ᴿ→p⋠ℓₒ ≈μ o∈A o∈μ

≈μ→⊢μ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  ------------------------------------
  → Σ₁ ⊢ μ₁ × Σ₂ ⊢ μ₂
≈μ→⊢μ ≈ᵘ-∅ = ∅⊢∅ , ∅⊢∅
≈μ→⊢μ (≈ᵘ-new-eq ≈μ {T = _ ofᵀ _} _ ≈v)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using ⊢v₁ , ⊢v₂ ← ≈v→⊢v ≈v
  = ⊢μ-new ⊢v₁ ⊢μ₁ , ⊢μ-new ⊢v₂ ⊢μ₂
≈μ→⊢μ (≈ᵘ-new-l ≈μ {T = _ ofᵀ _} _ ⊢v₁)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = ⊢μ-new ⊢v₁ ⊢μ₁ , ⊢μ₂
≈μ→⊢μ (≈ᵘ-new-r ≈μ {T = _ ofᵀ _} _ ⊢v₂)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = ⊢μ₁ , ⊢μ-new ⊢v₂ ⊢μ₂
≈μ→⊢μ (≈ᵘ-update-eq ≈μ {T = _ ofᵀ _} ≼₁ ≼₂ x₃ o₁∈Σ₁ o₂∈Σ₂ o₁∈μ₁ o₂∈μ₂ ≈v)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using ⊢v₁ , ⊢v₂ ← ≈v→⊢v ≈v
  = ⊢μ-update ⊢v₁ ⊢μ₁ o₁∈Σ₁ o₁∈μ₁ ≼₁ , ⊢μ-update ⊢v₂ ⊢μ₂ o₂∈Σ₂ o₂∈μ₂ ≼₂
≈μ→⊢μ (≈ᵘ-update-l ≈μ {T = _ ofᵀ _} ≼₁ _ o₁∈Σ₁ o₁∈μ₁ ⊢v₁)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = ⊢μ-update ⊢v₁ ⊢μ₁ o₁∈Σ₁ o₁∈μ₁ ≼₁ , ⊢μ₂
≈μ→⊢μ (≈ᵘ-update-r ≈μ {T = _ ofᵀ _} ≼₂ _ o₂∈Σ₂ o₂∈μ₂ ⊢v₂)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = ⊢μ₁ , ⊢μ-update ⊢v₂ ⊢μ₂ o₂∈Σ₂ o₂∈μ₂ ≼₂

o∈ᴱA→o<μ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o₁ o₂}
  → (o₁ , o₂) ∈ᴱ A
  -----------------------------
  → o₁ < ∥ μ₁ ∥ × o₂ < ∥ μ₂ ∥
o∈ᴱA→o<μ (≈ᵘ-new-eq ≈μ _ _) Hereᴱ = s≤s ≤-refl , s≤s ≤-refl
o∈ᴱA→o<μ (≈ᵘ-new-eq ≈μ _ _) (Thereᴱ-eq _ _ o∈A) = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in s≤s (<⇒≤ <₁) , s≤s (<⇒≤ <₂)
o∈ᴱA→o<μ (≈ᵘ-new-l ≈μ _ _) (Thereᴱ-l _ o∈A) = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in s≤s (<⇒≤ <₁) , <₂
o∈ᴱA→o<μ (≈ᵘ-new-r ≈μ _ _) (Thereᴱ-r _ o∈A) = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in <₁ , s≤s (<⇒≤ <₂)
o∈ᴱA→o<μ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) o∈A = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in s≤s (<⇒≤ <₁) , s≤s (<⇒≤ <₂)
o∈ᴱA→o<μ (≈ᵘ-update-l ≈μ _ _ _ _ _) o∈A = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in s≤s (<⇒≤ <₁) , <₂
o∈ᴱA→o<μ (≈ᵘ-update-r ≈μ _ _ _ _ _) o∈A = let <₁ , <₂ = o∈ᴱA→o<μ ≈μ o∈A in <₁ , s≤s (<⇒≤ <₂)

o∈ᴸA→o<μ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o}
  → o ∈ᴸ A
  -----------------------------
  → o < ∥ μ₁ ∥
o∈ᴸA→o<μ (≈ᵘ-new-eq ≈μ _ _) (Thereᴸ-eq _ o∈A) = s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ o∈A))
o∈ᴸA→o<μ (≈ᵘ-new-l ≈μ _ _) Hereᴸ = s≤s ≤-refl
o∈ᴸA→o<μ (≈ᵘ-new-l ≈μ _ _) (Thereᴸ-l _ o∈A) = s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ o∈A))
o∈ᴸA→o<μ (≈ᵘ-new-r ≈μ _ _) (Thereᴸ-r o∈A) = o∈ᴸA→o<μ ≈μ o∈A
o∈ᴸA→o<μ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) o∈A = s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ o∈A))
o∈ᴸA→o<μ (≈ᵘ-update-l ≈μ _ _ _ _ _) o∈A = s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ o∈A))
o∈ᴸA→o<μ (≈ᵘ-update-r ≈μ _ _ _ _ _) o∈A = o∈ᴸA→o<μ ≈μ o∈A

o∈ᴿA→o<μ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o}
  → o ∈ᴿ A
  -----------------------------
  → o < ∥ μ₂ ∥
o∈ᴿA→o<μ (≈ᵘ-new-eq ≈μ _ _) (Thereᴿ-eq _ o∈A) = s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ o∈A))
o∈ᴿA→o<μ (≈ᵘ-new-l ≈μ _ _) (Thereᴿ-l o∈A) = o∈ᴿA→o<μ ≈μ o∈A
o∈ᴿA→o<μ (≈ᵘ-new-r ≈μ _ _) Hereᴿ = s≤s ≤-refl
o∈ᴿA→o<μ (≈ᵘ-new-r ≈μ _ _) (Thereᴿ-r _ o∈A) = s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ o∈A))
o∈ᴿA→o<μ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) o∈A = s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ o∈A))
o∈ᴿA→o<μ (≈ᵘ-update-l ≈μ _ _ _ _ _) o∈A = o∈ᴿA→o<μ ≈μ o∈A
o∈ᴿA→o<μ (≈ᵘ-update-r ≈μ _ _ _ _ _) o∈A = s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ o∈A))

new→largerᴱ
  : ∀ {A Σ₁ Σ₂ ℓₒ} {μ₁ μ₂}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------
  → AddrLargerThanCtxᴱ ∥ μ₁ ∥ ∥ μ₂ ∥ A
new→largerᴱ ≈ᵘ-∅ = (λ ()) , (λ ()) , (λ ())
new→largerᴱ (≈ᵘ-new-eq ≈μ _ _)
  = (λ { Hereᴱ → s≤s ≤-refl , s≤s ≤-refl
       ; (Thereᴱ-eq x x₁ x₂) → s≤s (<⇒≤ x) , s≤s (<⇒≤ x₁) })
  , (λ { (Thereᴸ-eq x x₂) → s≤s (<⇒≤ x) })
  , (λ { (Thereᴿ-eq x x₂) → s≤s (<⇒≤ x) })
new→largerᴱ (≈ᵘ-new-l ≈μ _ _)
  = (λ { (Thereᴱ-l x x₁) → s≤s (<⇒≤ x) , proj₂ (o∈ᴱA→o<μ ≈μ x₁) })
  , (λ { Hereᴸ → s≤s ≤-refl
       ; (Thereᴸ-l x x₁) → s≤s (<⇒≤ x) })
  , (λ { (Thereᴿ-l x) → o∈ᴿA→o<μ ≈μ x })
new→largerᴱ (≈ᵘ-new-r ≈μ _ _)
  = (λ { (Thereᴱ-r x x₁) → proj₁ (o∈ᴱA→o<μ ≈μ x₁) , s≤s (<⇒≤ x) })
  , (λ { (Thereᴸ-r x) → o∈ᴸA→o<μ ≈μ x })
  , (λ { Hereᴿ → s≤s ≤-refl
       ; (Thereᴿ-r x x₁) → s≤s (<⇒≤ x) })
new→largerᴱ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _)
  = (λ { x → let <₁ , <₂ = o∈ᴱA→o<μ ≈μ x in s≤s (<⇒≤ <₁) , s≤s (<⇒≤ <₂) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ x)) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ x)) })
new→largerᴱ (≈ᵘ-update-l ≈μ _ _ _ _ _)
  = (λ { x → let <₁ , <₂ = o∈ᴱA→o<μ ≈μ x in s≤s (<⇒≤ <₁) , <₂ })
  , (λ { x → s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ x)) })
  , (λ { x → o∈ᴿA→o<μ ≈μ x })
new→largerᴱ (≈ᵘ-update-r ≈μ _ _ _ _ _)
  = (λ { x → let <₁ , <₂ = o∈ᴱA→o<μ ≈μ x in <₁ , s≤s (<⇒≤ <₂) })
  , (λ { x → o∈ᴸA→o<μ ≈μ x })
  , (λ { x → s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ x)) })

new→largerᴸ
  : ∀ {A Σ₁ Σ₂ ℓₒ} {μ₁ μ₂}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------
  → AddrLargerThanCtxᴸ ∥ μ₁ ∥ A
new→largerᴸ ≈ᵘ-∅ = (λ ()) , (λ ())
new→largerᴸ (≈ᵘ-new-eq ≈μ _ _)
  = (λ { Hereᴱ → s≤s ≤-refl
       ; (Thereᴱ-eq x x₁ x₂) → s≤s (<⇒≤ x) })
  , (λ { (Thereᴸ-eq x x₁) → s≤s (<⇒≤ x) })
new→largerᴸ (≈ᵘ-new-l ≈μ _ _)
  = (λ { (Thereᴱ-l x x₁) → s≤s (<⇒≤ x) })
  , (λ { Hereᴸ → s≤s ≤-refl
       ; (Thereᴸ-l x x₁) → s≤s (<⇒≤ x) })
new→largerᴸ (≈ᵘ-new-r ≈μ _ _)
  = (λ { (Thereᴱ-r x x₁) → proj₁ (o∈ᴱA→o<μ ≈μ x₁) })
  , (λ { (Thereᴸ-r x) → o∈ᴸA→o<μ ≈μ x })
new→largerᴸ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _)
  = (λ { x → s≤s (<⇒≤ (proj₁ (o∈ᴱA→o<μ ≈μ x))) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ x)) })
new→largerᴸ (≈ᵘ-update-l ≈μ _ _ _ _ _)
  = (λ { x → s≤s (<⇒≤ (proj₁ (o∈ᴱA→o<μ ≈μ x))) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴸA→o<μ ≈μ x)) })
new→largerᴸ (≈ᵘ-update-r ≈μ _ _ _ _ _)
  = (λ { x → proj₁ (o∈ᴱA→o<μ ≈μ x) })
  , (λ { x → o∈ᴸA→o<μ ≈μ x })

new→largerᴿ
  : ∀ {A Σ₁ Σ₂ ℓₒ} {μ₁ μ₂}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------
  → AddrLargerThanCtxᴿ ∥ μ₂ ∥ A
new→largerᴿ ≈ᵘ-∅ = (λ ()) , (λ ())
new→largerᴿ (≈ᵘ-new-eq ≈μ _ _)
  = (λ { Hereᴱ → s≤s ≤-refl
       ; (Thereᴱ-eq x x₁ x₂) → s≤s (<⇒≤ x₁) })
  , (λ { (Thereᴿ-eq x x₁) → s≤s (<⇒≤ x) })
new→largerᴿ (≈ᵘ-new-l ≈μ _ _)
  = (λ { (Thereᴱ-l x x₁) → proj₂ (o∈ᴱA→o<μ ≈μ x₁) })
  , (λ { (Thereᴿ-l x) → o∈ᴿA→o<μ ≈μ x })
new→largerᴿ (≈ᵘ-new-r ≈μ _ _)
  = (λ { (Thereᴱ-r x x₁) → s≤s (<⇒≤ (proj₂ (o∈ᴱA→o<μ ≈μ x₁))) })
  , (λ { Hereᴿ → s≤s ≤-refl
       ; (Thereᴿ-r x x₁) → s≤s (<⇒≤ x) })
new→largerᴿ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _)
  = (λ { x → s≤s (<⇒≤ (proj₂ (o∈ᴱA→o<μ ≈μ x))) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ x)) })
new→largerᴿ (≈ᵘ-update-l ≈μ _ _ _ _ _)
  = (λ { x → proj₂ (o∈ᴱA→o<μ ≈μ x) })
  , (λ { x → o∈ᴿA→o<μ ≈μ x })
new→largerᴿ (≈ᵘ-update-r ≈μ _ _ _ _ _)
  = (λ { x → s≤s (<⇒≤ (proj₂ (o∈ᴱA→o<μ ≈μ x))) })
  , (λ { x → s≤s (<⇒≤ (o∈ᴿA→o<μ ≈μ x)) })

≈ᵛ-relax-A-newᴱ
  : ∀ {A Σ₁ Σ₂ ℓₒ T μ₁ μ₂} {v₁ v₂ : Value 0}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  -------------------------------------------------------------
  → (∥ μ₁ ∥ , ∥ μ₂ ∥) ∷ᴱ A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵛ-relax-A-newᴱ ≈μ ≈v = ≈ᵛ-relax-A ≈v (⊆ᴬ-consᴱ (new→largerᴱ ≈μ))

≈ᵛ-relax-A-newᴸ
  : ∀ {A Σ₁ Σ₂ ℓₒ T μ₁ μ₂} {v₁ v₂ : Value 0}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  -------------------------------------------------------------
  → ∥ μ₁ ∥ ∷ᴸ A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵛ-relax-A-newᴸ ≈μ ≈v = ≈ᵛ-relax-A ≈v (⊆ᴬ-consᴸ (new→largerᴸ ≈μ))

≈ᵛ-relax-A-newᴿ
  : ∀ {A Σ₁ Σ₂ ℓₒ T μ₁ μ₂} {v₁ v₂ : Value 0}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  -------------------------------------------------------------
  → ∥ μ₂ ∥ ∷ᴿ A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵛ-relax-A-newᴿ ≈μ ≈v = ≈ᵛ-relax-A ≈v (⊆ᴬ-consᴿ (new→largerᴿ ≈μ))

A-warpᴱ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ o₁ o₂}
  → (o₁ , o₂) ∷ᴱ A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------------
  → ∃[ Σ₁' ] ∃[ Σ₂' ] ∃[ μ₁' ] ∃[ μ₂' ]
      A ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
A-warpᴱ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) = A-warpᴱ ≈μ
A-warpᴱ (≈ᵘ-update-l ≈μ _ _ _ _ _) = A-warpᴱ ≈μ
A-warpᴱ (≈ᵘ-update-r ≈μ _ _ _ _ _) = A-warpᴱ ≈μ
A-warpᴱ (≈ᵘ-new-eq ≈μ _ _) = _ , _ , _ , _ , ≈μ

A-warpᴸ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ o}
  → o ∷ᴸ A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------------
  → ∃[ Σ₁' ] ∃[ Σ₂' ] ∃[ μ₁' ] ∃[ μ₂' ]
      A ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
A-warpᴸ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) = A-warpᴸ ≈μ
A-warpᴸ (≈ᵘ-update-l ≈μ _ _ _ _ _) = A-warpᴸ ≈μ
A-warpᴸ (≈ᵘ-update-r ≈μ _ _ _ _ _) = A-warpᴸ ≈μ
A-warpᴸ (≈ᵘ-new-l ≈μ _ _) = _ , _ , _ , _ , ≈μ

A-warpᴿ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ o}
  → o ∷ᴿ A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  --------------------------------------------
  → ∃[ Σ₁' ] ∃[ Σ₂' ] ∃[ μ₁' ] ∃[ μ₂' ]
      A ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
A-warpᴿ (≈ᵘ-update-eq ≈μ _ _ _ _ _ _ _ _) = A-warpᴿ ≈μ
A-warpᴿ (≈ᵘ-update-l ≈μ _ _ _ _ _) = A-warpᴿ ≈μ
A-warpᴿ (≈ᵘ-update-r ≈μ _ _ _ _ _) = A-warpᴿ ≈μ
A-warpᴿ (≈ᵘ-new-r ≈μ _ _) = _ , _ , _ , _ , ≈μ

≡-dec-addr-pair
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ (o₁ o₂ o₃ o₄ : Addr)
  → (o₁ , o₂) ∈ᴱ A
  → (o₃ , o₄) ∈ᴱ A
  -----------------------------------
  → o₁ ≡ o₃ × o₂ ≡ o₄
  ⊎ o₁ ≢ o₃ × o₂ ≢ o₄
≡-dec-addr-pair ≈μ o₁ o₂ o₃ o₄ o∈A o'∈A with o₁ ≟ o₃ | o₂ ≟ o₄
≡-dec-addr-pair ≈μ o₁ o₂ o₃ o₄ o∈A o'∈A | yes refl | yes refl
  = inj₁ (refl , refl)
≡-dec-addr-pair ≈μ o₁ o₂ o₃ o₄ o∈A o'∈A | no ne | no ne' = inj₂ (ne , ne')
≡-dec-addr-pair ≈μ o₁ o₂ o₃ o₄ o∈A o'∈A | no ne | yes refl
  with o∈A | o'∈A
... | Hereᴱ | Hereᴱ = ⊥-elim (ne refl)
... | Hereᴱ | Thereᴱ-eq _ <₁ _ = ⊥-elim (<⇒≢ <₁ refl)
... | Thereᴱ-eq _ <₁ _ | Hereᴱ = ⊥-elim (<⇒≢ <₁ refl)
... | Thereᴱ-eq _ _ o∈A | Thereᴱ-eq _ _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴱ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A
... | Thereᴱ-l _ o∈A | Thereᴱ-l _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴸ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A
... | Thereᴱ-r _ o∈A | Thereᴱ-r _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴿ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A
≡-dec-addr-pair ≈μ o₁ o₂ o₃ o₄ o∈A o'∈A | yes refl | no ne
  with o∈A | o'∈A
... | Hereᴱ | Hereᴱ = ⊥-elim (ne refl)
... | Hereᴱ | Thereᴱ-eq <₁ _ _ = ⊥-elim (<⇒≢ <₁ refl)
... | Thereᴱ-eq <₁ _ _ | Hereᴱ = ⊥-elim (<⇒≢ <₁ refl)
... | Thereᴱ-eq _ _ o∈A | Thereᴱ-eq _ _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴱ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A
... | Thereᴱ-l _ o∈A | Thereᴱ-l _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴸ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A
... | Thereᴱ-r _ o∈A | Thereᴱ-r _ o'∈A
  using _ , _ , _ , _ , ≈μ ← A-warpᴿ ≈μ = ≡-dec-addr-pair ≈μ _ _ _ _ o∈A o'∈A


≈ᵘ-applyᴱ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂ ℓₒ}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o₁ o₂}
  → (o₁ , o₂) ∈ᴱ A
  ---------------------------------------------
  → ∃[ p ] ∃[ v₁ ] ∃[ v₂ ] ∃[ T ]
      ⌊ p ⌋ ≼ ℓₒ
    × o₁ ⦂ T ∈ Σ₁
    × o₂ ⦂ T ∈ Σ₂
    × o₁ ↦ (v₁ , p) ∈ μ₁
    × o₂ ↦ (v₂ , p) ∈ μ₂
    × A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵘ-applyᴱ (≈ᵘ-new-eq ≈μ p≼ℓₒ ≈v) Hereᴱ
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = _ , _ , _ , _ , p≼ℓₒ , Hereˢ , Hereˢ , new→↦ , new→↦
  , ≈ᵛ-relax-Σ (≈ᵛ-relax-A-newᴱ ≈μ ≈v) (⊆-new ⊢μ₁) (⊆-new ⊢μ₂)
≈ᵘ-applyᴱ (≈ᵘ-new-eq ≈μ _ ≈v) (Thereᴱ-eq _ _ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , o₁∈μ₁ , o₂∈μ₂ , ≈v ← ≈ᵘ-applyᴱ ≈μ o∈A
  using o₁<μ₁ ← ∈μ→< o₁∈μ₁
  using o₂<μ₂ ← ∈μ→< o₂∈μ₂
  = _ , _ , _ , _ , p≼ℓₒ , Thereˢ o₁<μ₁ o₁∈Σ₁ , Thereˢ o₂<μ₂ o₂∈Σ₂
  , Thereᵘ (<⇒≢ o₁<μ₁) o₁∈μ₁ , Thereᵘ (<⇒≢ o₂<μ₂) o₂∈μ₂
  , ≈ᵛ-relax-Σ (≈ᵛ-relax-A-newᴱ ≈μ ≈v) (⊆-new ⊢μ₁) (⊆-new ⊢μ₂)
≈ᵘ-applyᴱ (≈ᵘ-new-l ≈μ _ _) (Thereᴱ-l _ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , o₁∈μ₁ , o₂∈μ₂ , ≈v
    ← ≈ᵘ-applyᴱ ≈μ o∈A
  = _ , _ , _ , _ , p≼ℓₒ , Thereˢ (∈μ→< o₁∈μ₁) o₁∈Σ₁ , o₂∈Σ₂
  , Thereᵘ (<⇒≢ (∈μ→< o₁∈μ₁)) o₁∈μ₁ , o₂∈μ₂
  , ≈ᵛ-relax-Σ (≈ᵛ-relax-A-newᴸ ≈μ ≈v) (⊆-new ⊢μ₁) ⊆-refl
≈ᵘ-applyᴱ (≈ᵘ-new-r ≈μ _ _) (Thereᴱ-r _ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , o₁∈μ₁ , o₂∈μ₂ , ≈v
    ← ≈ᵘ-applyᴱ ≈μ o∈A
  = _ , _ , _ , _ , p≼ℓₒ , o₁∈Σ₁ , Thereˢ (∈μ→< o₂∈μ₂) o₂∈Σ₂
  , o₁∈μ₁ , Thereᵘ (<⇒≢ (∈μ→< o₂∈μ₂)) o₂∈μ₂
  , ≈ᵛ-relax-Σ (≈ᵛ-relax-A-newᴿ ≈μ ≈v) ⊆-refl (⊆-new ⊢μ₂)
≈ᵘ-applyᴱ (≈ᵘ-update-eq ≈μ {o₁} {o₂} _ _ o∈A o₁∈Σ₁ o₂∈Σ₂ o₁∈μ o₂∈μ ≈v) {o₁'} {o₂'} o'∈A
  with ≡-dec-addr-pair ≈μ o₁' o₂' o₁ o₂ o'∈A o∈A
... | inj₁ (refl , refl)
  using <₁ , <₂ ← o∈ᴱA→o<μ ≈μ o'∈A
  using p'≼ℓₒ ← ∈ᴱ→p≼ℓₒ ≈μ o∈A o₁∈μ o₂∈μ
  = _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , Hereᵘ (<⇒≤ <₁) , Hereᵘ (<⇒≤ <₂) , ≈v
... | inj₂ (ne₁ , ne₂)
  using _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , o₁∈μ , o₂∈μ , ≈v ← ≈ᵘ-applyᴱ ≈μ o'∈A
  = _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂ , Thereᵘ ne₁ o₁∈μ , Thereᵘ ne₂ o₂∈μ , ≈v
≈ᵘ-applyᴱ (≈ᵘ-update-l ≈μ {o = o₁'} {T = _ ofᵀ _} _ o∈A o₁∈Σ₁ o₁∈μ₁ ⊢v₁) {o₁} o'∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  with ≈ᵘ-applyᴱ ≈μ o'∈A
... | _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁' , o₂∈Σ₂ , o₁∈μ₁' , o₂∈μ₂ , ≈v
  -- using _ , ⊢v₂ ← ≈v→⊢v ≈v
  with o₁ ≟ o₁'
... | no ne = _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁' , o₂∈Σ₂ , Thereᵘ ne o₁∈μ₁' , o₂∈μ₂ , ≈v
... | yes refl
  with ∈Σ-det o₁∈Σ₁ o₁∈Σ₁'
... | refl
  with ∈μ-det o₁∈μ₁ o₁∈μ₁'
... | refl
  using p'⋠ℓₒ ← ∈ᴸ→p⋠ℓₒ ≈μ o∈A o₁∈μ₁
  = ⊥-elim (p'⋠ℓₒ p'≼ℓₒ)
≈ᵘ-applyᴱ (≈ᵘ-update-r ≈μ {o = o₂'} {T = _ ofᵀ _} _ o∈A o₂∈Σ₂ o₂∈μ₂ ⊢v₂) {_} {o₂} o'∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  with ≈ᵘ-applyᴱ ≈μ o'∈A
... | _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂' , o₁∈μ₁ , o₂∈μ₂' , ≈v
  with o₂ ≟ o₂'
... | no ne = _ , _ , _ , _ , p'≼ℓₒ , o₁∈Σ₁ , o₂∈Σ₂' , o₁∈μ₁ , Thereᵘ ne o₂∈μ₂' , ≈v
... | yes refl
  with ∈Σ-det o₂∈Σ₂ o₂∈Σ₂'
... | refl
  with ∈μ-det o₂∈μ₂ o₂∈μ₂'
... | refl
  using p'⋠ℓₒ ← ∈ᴿ→p⋠ℓₒ ≈μ o∈A o₂∈μ₂
  = ⊥-elim (p'⋠ℓₒ p'≼ℓₒ)

≈ᵘ-applyᴸ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂} {ℓₒ : Label}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o}
  → o ∈ᴸ A
  ---------------------------------------------
  → ∃[ p' ] ∃[ p ] ∃[ r ] ∃[ T ]
      ⌊ p' ⌋ ⋠ ℓₒ
    × ⌊ p' ⌋ ≼ ⌊ p ⌋
    × o ⦂ T ∈ Σ₁
    × o ↦ (r of p , p') ∈ μ₁
    × ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
≈ᵘ-applyᴸ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴸ-eq x₂ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'≼ℓₒ , p'≼p , o∈Σ₁ , v∈μ₁ , ⊢v₁ ← ≈ᵘ-applyᴸ ≈μ o∈A
  = _ , _ , _ , _ , p'≼ℓₒ , p'≼p , Thereˢ x₂ o∈Σ₁ , Thereᵘ (<⇒≢ x₂) v∈μ₁ , relax-Σ ⊢v₁ (⊆-new ⊢μ₁)
≈ᵘ-applyᴸ (≈ᵘ-new-l ≈μ x x₁) Hereᴸ
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = _ , _ , _ , _ , x , ≼-refl , Hereˢ , Hereᵘ ≤-refl , relax-Σ x₁ (⊆-new ⊢μ₁)
≈ᵘ-applyᴸ (≈ᵘ-new-l ≈μ x x₁) (Thereᴸ-l x₂ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'≼ℓₒ , p'≼p , o∈Σ₁ , v∈μ₁ , ⊢v₁ ← ≈ᵘ-applyᴸ ≈μ o∈A
  = _ , _ , _ , _ , p'≼ℓₒ , p'≼p , Thereˢ x₂ o∈Σ₁ , Thereᵘ (<⇒≢ x₂) v∈μ₁ , relax-Σ ⊢v₁ (⊆-new ⊢μ₁)
≈ᵘ-applyᴸ (≈ᵘ-new-r ≈μ x x₁) (Thereᴸ-r o∈A)
  = ≈ᵘ-applyᴸ ≈μ o∈A
≈ᵘ-applyᴸ (≈ᵘ-update-eq ≈μ {o₁ = o'} p'≼p₁ p'≼p₂ o∈A' o∈Σ₁ o∈Σ₂ v∈μ₁ v∈μ₂ ≈v) {o} o∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₁' , v∈μ₁' , ⊢v₁ ← ≈ᵘ-applyᴸ ≈μ o∈A
  with o ≟ o'
... | no ne = _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₁' , Thereᵘ ne v∈μ₁' , ⊢v₁
... | yes refl
  with ∈Σ-det o∈Σ₁ o∈Σ₁' | ∈μ-det v∈μ₁ v∈μ₁'
... | refl | refl
  = ⊥-elim (p'⋠ℓₒ (∈ᴱ→p≼ℓₒ ≈μ o∈A' v∈μ₁ v∈μ₂))
≈ᵘ-applyᴸ (≈ᵘ-update-l ≈μ {o = o'} p'≼p o∈A' o∈Σ₁ v∈μ₁ ⊢v₁') {o} o∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  with o ≟ o'
... | no ne
  using _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₁' , v∈μ₁' , ⊢v₁ ← ≈ᵘ-applyᴸ ≈μ o∈A
  = _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₁' , Thereᵘ ne v∈μ₁' , ⊢v₁
... | yes refl
  = _ , _ , _ , _ , ∈ᴸ→p⋠ℓₒ ≈μ o∈A' v∈μ₁ , p'≼p , o∈Σ₁ , Hereᵘ (<⇒≤ (∈μ→< v∈μ₁)) , ⊢v₁'
≈ᵘ-applyᴸ (≈ᵘ-update-r ≈μ x x₁ x₂ x₃ x₄) o∈A = ≈ᵘ-applyᴸ ≈μ o∈A

≈ᵘ-applyᴿ
  : ∀ {A Σ₁ Σ₂ μ₁ μ₂} {ℓₒ : Label}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o}
  → o ∈ᴿ A
  ---------------------------------------------
  → ∃[ p' ] ∃[ p ] ∃[ r ] ∃[ T ]
      ⌊ p' ⌋ ⋠ ℓₒ
    × ⌊ p' ⌋ ≼ ⌊ p ⌋
    × o ⦂ T ∈ Σ₂
    × o ↦ (r of p , p') ∈ μ₂
    × ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r of p) ⦂ T
≈ᵘ-applyᴿ (≈ᵘ-new-eq ≈μ x x₁) (Thereᴿ-eq x₂ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'≼ℓₒ , p'≼p , o∈Σ₂ , v∈μ₂ , ⊢v₂ ← ≈ᵘ-applyᴿ ≈μ o∈A
  = _ , _ , _ , _ , p'≼ℓₒ , p'≼p , Thereˢ x₂ o∈Σ₂ , Thereᵘ (<⇒≢ x₂) v∈μ₂ , relax-Σ ⊢v₂ (⊆-new ⊢μ₂)
≈ᵘ-applyᴿ (≈ᵘ-new-r ≈μ x x₁) Hereᴿ
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = _ , _ , _ , _ , x , ≼-refl , Hereˢ , Hereᵘ ≤-refl , relax-Σ x₁ (⊆-new ⊢μ₂)
≈ᵘ-applyᴿ (≈ᵘ-new-r ≈μ x x₁) (Thereᴿ-r x₂ o∈A)
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'≼ℓₒ , p'≼p , o∈Σ₂ , v∈μ₂ , ⊢v₂ ← ≈ᵘ-applyᴿ ≈μ o∈A
  = _ , _ , _ , _ , p'≼ℓₒ , p'≼p , Thereˢ x₂ o∈Σ₂ , Thereᵘ (<⇒≢ x₂) v∈μ₂ , relax-Σ ⊢v₂ (⊆-new ⊢μ₂)
≈ᵘ-applyᴿ (≈ᵘ-new-l ≈μ x x₁) (Thereᴿ-l o∈A)
  = ≈ᵘ-applyᴿ ≈μ o∈A
≈ᵘ-applyᴿ (≈ᵘ-update-eq ≈μ {o₂ = o'} p'≼p₁ p'≼p₂ o∈A' o∈Σ₁ o∈Σ₂ v∈μ₁ v∈μ₂ ≈v) {o} o∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₂' , v∈μ₂' , ⊢v₂ ← ≈ᵘ-applyᴿ ≈μ o∈A
  with o ≟ o'
... | no ne = _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₂' , Thereᵘ ne v∈μ₂' , ⊢v₂
... | yes refl
  with ∈Σ-det o∈Σ₂ o∈Σ₂' | ∈μ-det v∈μ₂ v∈μ₂'
... | refl | refl
  = ⊥-elim (p'⋠ℓₒ (∈ᴱ→p≼ℓₒ ≈μ o∈A' v∈μ₁ v∈μ₂))
≈ᵘ-applyᴿ (≈ᵘ-update-l ≈μ {o = o'} _ _ _ _ _) {o} o∈A = ≈ᵘ-applyᴿ ≈μ o∈A
≈ᵘ-applyᴿ (≈ᵘ-update-r ≈μ {o = o'} p'≼p o∈A' o∈Σ₂ v∈μ₂ ⊢v₂') {o} o∈A
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  with o ≟ o'
... | no ne
  using _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₂' , v∈μ₂' , ⊢v₂ ← ≈ᵘ-applyᴿ ≈μ o∈A
  = _ , _ , _ , _ , p'⋠ℓₒ , p'≼p , o∈Σ₂' , Thereᵘ ne v∈μ₂' , ⊢v₂
... | yes refl
  = _ , _ , _ , _ , ∈ᴿ→p⋠ℓₒ ≈μ o∈A' v∈μ₂ , p'≼p , o∈Σ₂ , Hereᵘ (<⇒≤ (∈μ→< v∈μ₂)) , ⊢v₂'


p⋠ℓₒ→∈ᴸ
  : ∀ {A ℓₒ Σ₁ Σ₂ μ₁ μ₂ o v p}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⌊ p ⌋ ⋠ ℓₒ
  → o ↦ (v , p) ∈ μ₁
  ---------------------------------------
  → o ∈ᴸ A
p⋠ℓₒ→∈ᴸ (≈ᵘ-new-eq ≈μ p≼ℓₒ x₁) p⋠ℓₒ (Hereᵘ x₂) = ⊥-elim (p⋠ℓₒ p≼ℓₒ)
p⋠ℓₒ→∈ᴸ (≈ᵘ-new-eq ≈μ p≼ℓₒ x₁) p⋠ℓₒ (Thereᵘ x₂ o∈μ)
  using o∈A ← p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ
  = Thereᴸ-eq (o∈ᴸA→o<μ ≈μ o∈A) o∈A
p⋠ℓₒ→∈ᴸ (≈ᵘ-new-l ≈μ x x₁) p⋠ℓₒ (Hereᵘ x₂) = Hereᴸ
p⋠ℓₒ→∈ᴸ (≈ᵘ-new-l ≈μ x x₁) p⋠ℓₒ (Thereᵘ x₂ o∈μ)
  using o∈A ← p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ
  = Thereᴸ-l (o∈ᴸA→o<μ ≈μ o∈A) o∈A
p⋠ℓₒ→∈ᴸ (≈ᵘ-new-r ≈μ x x₁) p⋠ℓₒ o∈μ = Thereᴸ-r (p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ)
p⋠ℓₒ→∈ᴸ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ o∈μ x₄ x₅) p⋠ℓₒ (Hereᵘ x₆) = p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴸ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) p⋠ℓₒ (Thereᵘ x₆ o∈μ) = p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴸ (≈ᵘ-update-l ≈μ _ o∈A x₁ x₂ x₃) p⋠ℓₒ (Hereᵘ x₄) = o∈A
p⋠ℓₒ→∈ᴸ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) p⋠ℓₒ (Thereᵘ x₄ o∈μ) = p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴸ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) p⋠ℓₒ o∈μ = p⋠ℓₒ→∈ᴸ ≈μ p⋠ℓₒ o∈μ

p⋠ℓₒ→∈ᴿ
  : ∀ {A : AddrCtx} {ℓₒ : Label} {Σ₁ Σ₂ μ₁ μ₂ o v p}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⌊ p ⌋ ⋠ ℓₒ
  → o ↦ (v , p) ∈ μ₂
  ---------------------------------------
  → o ∈ᴿ A
p⋠ℓₒ→∈ᴿ (≈ᵘ-new-eq ≈μ p≼ℓₒ x₁) p⋠ℓₒ (Hereᵘ x₂) = ⊥-elim (p⋠ℓₒ p≼ℓₒ)
p⋠ℓₒ→∈ᴿ (≈ᵘ-new-eq ≈μ p≼ℓₒ x₁) p⋠ℓₒ (Thereᵘ x₂ o∈μ)
  using o∈A ← p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
  = Thereᴿ-eq (o∈ᴿA→o<μ ≈μ o∈A) o∈A
p⋠ℓₒ→∈ᴿ (≈ᵘ-new-r ≈μ x x₁) p⋠ℓₒ (Hereᵘ x₂) = Hereᴿ
p⋠ℓₒ→∈ᴿ (≈ᵘ-new-r ≈μ x x₁) p⋠ℓₒ (Thereᵘ x₂ o∈μ)
  using o∈A ← p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
  = Thereᴿ-r (o∈ᴿA→o<μ ≈μ o∈A) o∈A
p⋠ℓₒ→∈ᴿ (≈ᵘ-new-l ≈μ x x₁) p⋠ℓₒ o∈μ = Thereᴿ-l (p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ)
p⋠ℓₒ→∈ᴿ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ o∈μ x₅) p⋠ℓₒ (Hereᵘ x₆) = p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴿ (≈ᵘ-update-eq ≈μ _ _ x x₁ x₂ x₃ x₄ x₅) p⋠ℓₒ (Thereᵘ x₆ o∈μ) = p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴿ (≈ᵘ-update-r ≈μ _ o∈A x₁ x₂ x₃) p⋠ℓₒ (Hereᵘ x₄) = o∈A
p⋠ℓₒ→∈ᴿ (≈ᵘ-update-r ≈μ _ x x₁ x₂ x₃) p⋠ℓₒ (Thereᵘ x₄ o∈μ) = p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
p⋠ℓₒ→∈ᴿ (≈ᵘ-update-l ≈μ _ x x₁ x₂ x₃) p⋠ℓₒ o∈μ = p⋠ℓₒ→∈ᴿ ≈μ p⋠ℓₒ o∈μ
