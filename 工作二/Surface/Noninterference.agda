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

module Surface.Noninterference
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Surface.Syntax
open import Surface.Typing
open import CastCalculus.Syntax
open import CastCalculus.Typing
open import CastCalculus.Heap
open import CastCalculus.HeapTyping
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.BigStep
open import Noninterference.HeapObservedEquiv
open import Noninterference.ObservedEquiv
open import Noninterference.Noninterference
open import Surface.ObservedEquiv
open import Surface.Syntax
open import Surface.Compile
open import Surface.CompilePreservation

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