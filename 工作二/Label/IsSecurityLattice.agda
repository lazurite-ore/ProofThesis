open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Level

module Label.IsSecurityLattice where

record SecurityLattice c ℓ : Set (Level.suc (c Level.⊔ ℓ)) where
  infix 5 _≼_
  field

    Label : Set

    ≡-dec : ∀ (ℓ₁ ℓ₂ : Label) → Dec (ℓ₁ ≡ ℓ₂)
    _≼_ : Label → Label → Set
    ⊥ : Label
    ⊤ : Label

    ⊥≼∙ : ∀ {ℓ} → ⊥ ≼ ℓ
    ∙≼⊤ : ∀ {ℓ} → ℓ ≼ ⊤
    ≼-refl : ∀ {ℓ} → ℓ ≼ ℓ
    ≼-anti-symm
      : ∀ {ℓ₁ ℓ₂}
      → ℓ₁ ≼ ℓ₂
      → ℓ₂ ≼ ℓ₁
      ------------
      → ℓ₁ ≡ ℓ₂
    ≼-trans
      : ∀ {ℓ₁ ℓ₂ ℓ₃}
      → ℓ₁ ≼ ℓ₂
      → ℓ₂ ≼ ℓ₃
      ------------
      → ℓ₁ ≼ ℓ₃
    ≼-dec : ∀ ℓ₁ ℓ₂ → Dec (ℓ₁ ≼ ℓ₂)
    
    _⋎_ : Label → Label → Label
    _⋏_ : Label → Label → Label

    ⊤⋎∙ : ∀ {ℓ} → ⊤ ⋎ ℓ ≡ ⊤
    ∙⋎⊤ : ∀ {ℓ} → ℓ ⋎ ⊤ ≡ ⊤
    ∙⋏⊥ : ∀ {ℓ} → ℓ ⋏ ⊥ ≡ ⊥
    ⊥⋏∙ : ∀ {ℓ} → ⊥ ⋏ ℓ ≡ ⊥

    ⊥⋎∙ : ∀ {ℓ} → ⊥ ⋎ ℓ ≡ ℓ
    ∙⋎⊥ : ∀ {ℓ} → ℓ ⋎ ⊥ ≡ ℓ

    ≼-join-self : ∀ {ℓ ℓ'} → ℓ ≼ (ℓ ⋎ ℓ')
    ≼-meet-self : ∀ {ℓ ℓ'} → (ℓ ⋏ ℓ') ≼ ℓ

    ≺-trans
      : ∀ {ℓ₁ ℓ₂ ℓ₃}
      → ¬ (ℓ₂ ≼ ℓ₁)
      → ℓ₂ ≼ ℓ₃
      -----------------
      → ¬ (ℓ₃ ≼ ℓ₁)

    join-≼
      : ∀ {ℓ₁ ℓ₂ ℓ}
      → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
      --------------------
      → ℓ₁ ≼ ℓ × ℓ₂ ≼ ℓ
    
    join-≼-rev
      : ∀ {ℓ₁ ℓ₂ ℓ}
      → ℓ₁ ≼ ℓ
      → ℓ₂ ≼ ℓ
      --------------------
      → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
    
    ≼-join
      : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄}
      → ℓ₁ ≼ ℓ₂
      → ℓ₃ ≼ ℓ₄
      --------------------------
      → (ℓ₁ ⋎ ℓ₃) ≼ (ℓ₂ ⋎ ℓ₄)

    ⋎-swap : ∀ ℓ ℓ' → ℓ ⋎ ℓ' ≡ ℓ' ⋎ ℓ
    ⋏-swap : ∀ ℓ ℓ' → ℓ ⋏ ℓ' ≡ ℓ' ⋏ ℓ

    ⋎-refl : ∀ ℓ → ℓ ⋎ ℓ ≡ ℓ
