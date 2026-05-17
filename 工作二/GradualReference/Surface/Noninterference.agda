open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.Product using (∃-syntax; _,_; _×_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Nat using (ℕ; suc)
open import Data.List using ([]; _∷_)
open import Data.Product using (_,_)
open import Data.Empty using (⊥-elim)
open import Data.Fin hiding (lift) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (true; false)
open import Function using (case_of_)


open import Label.SecurityLattice
open import Common

module GradualReference.Surface.Noninterference
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.HeapTyping
open import GradualReference.CastCalculus.Substitution
open import GradualReference.CastCalculus.SemanticAux
open import GradualReference.CastCalculus.BigStep
open import GradualReference.Noninterference.HeapObservedEquiv
open import GradualReference.Noninterference.ObservedEquiv
open import GradualReference.Noninterference.Noninterference
open import GradualReference.Surface.Typing
open import GradualReference.Surface.ObservedEquiv
open import GradualReference.Surface.Syntax
open import GradualReference.Surface.Compile
open import GradualReference.Surface.CompilePreservation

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
surface-noninterference ≈t ≈pc ct₁⇓v₁ ct₂⇓v₂
  using ct₁ , ct₂ , t₁↝ct₁ , t₂↝ct₂ , ct₁≈ct₂ ← ≈-surface→complie ≈t
  using _ , _ , _ , _ , _ , _ , ≈μ , ≈v ← tini ct₁≈ct₂ ≈ᵘ-∅ ≈pc ct₁⇓v₁ ct₂⇓v₂
  = _ , _ , _ , ≈μ , ≈v