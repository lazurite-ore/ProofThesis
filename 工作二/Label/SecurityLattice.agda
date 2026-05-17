open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Level using (0ℓ)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Label.IsSecurityLattice

module Label.SecurityLattice where

Lattice : Set₁
Lattice = SecurityLattice zero zero
  where open import Level

module API (𝓛 : Lattice) where

  open import Label.IsSecurityLattice

  Label : Set
  Label = SecurityLattice.Label 𝓛

  ≡-dec = SecurityLattice.≡-dec 𝓛
  
  infix 5 _≼_
  _≼_ : Label → Label → Set
  _≼_ = SecurityLattice._≼_ 𝓛

  ≡-dec-label : ∀ (ℓ₁ ℓ₂ : Label) → Dec (ℓ₁ ≡ ℓ₂)
  ≡-dec-label = SecurityLattice.≡-dec 𝓛
  ⊥ : Label
  ⊥ = SecurityLattice.⊥ 𝓛
  ⊤ : Label
  ⊤ = SecurityLattice.⊤ 𝓛
  ⊥≼∙ : ∀ {ℓ} → ⊥ ≼ ℓ
  ⊥≼∙ = SecurityLattice.⊥≼∙ 𝓛
  ∙≼⊤ : ∀ {ℓ} → ℓ ≼ ⊤
  ∙≼⊤ = SecurityLattice.∙≼⊤ 𝓛
  ≼-refl : ∀ {ℓ} → ℓ ≼ ℓ
  ≼-refl = SecurityLattice.≼-refl 𝓛
  ≼-anti-symm
    : ∀ {ℓ₁ ℓ₂}
    → ℓ₁ ≼ ℓ₂
    → ℓ₂ ≼ ℓ₁
    ------------
    → ℓ₁ ≡ ℓ₂
  ≼-anti-symm = SecurityLattice.≼-anti-symm 𝓛
  
  ≼-trans
    : ∀ {ℓ₁ ℓ₂ ℓ₃}
    → ℓ₁ ≼ ℓ₂
    → ℓ₂ ≼ ℓ₃
    ------------
    → ℓ₁ ≼ ℓ₃
  ≼-trans = SecurityLattice.≼-trans 𝓛
  
  ≼-dec : ∀ ℓ₁ ℓ₂ → Dec (ℓ₁ ≼ ℓ₂)
  ≼-dec = SecurityLattice.≼-dec 𝓛
  
  _⋎_ : Label → Label → Label
  _⋎_ = SecurityLattice._⋎_ 𝓛
  
  _⋏_ : Label → Label → Label
  _⋏_ = SecurityLattice._⋏_ 𝓛
  
  ⊤⋎∙ : ∀ {ℓ} → ⊤ ⋎ ℓ ≡ ⊤
  ⊤⋎∙ = SecurityLattice.⊤⋎∙ 𝓛
  
  ∙⋎⊤ : ∀ {ℓ} → ℓ ⋎ ⊤ ≡ ⊤
  ∙⋎⊤ = SecurityLattice.∙⋎⊤ 𝓛
  
  ∙⋏⊥ : ∀ {ℓ} → ℓ ⋏ ⊥ ≡ ⊥
  ∙⋏⊥ = SecurityLattice.∙⋏⊥ 𝓛
  
  ⊥⋏∙ : ∀ {ℓ} → ⊥ ⋏ ℓ ≡ ⊥
  ⊥⋏∙ = SecurityLattice.⊥⋏∙ 𝓛
  ⊥⋎∙ : ∀ {ℓ} → ⊥ ⋎ ℓ ≡ ℓ
  ⊥⋎∙ = SecurityLattice.⊥⋎∙ 𝓛
  ∙⋎⊥ : ∀ {ℓ} → ℓ ⋎ ⊥ ≡ ℓ
  ∙⋎⊥ = SecurityLattice.∙⋎⊥ 𝓛
  
  ≼-join-self : ∀ {ℓ ℓ'} → ℓ ≼ ℓ ⋎ ℓ'
  ≼-join-self = SecurityLattice.≼-join-self 𝓛
  
  ≼-meet-self : ∀ {ℓ ℓ'} → (ℓ ⋏ ℓ') ≼ ℓ
  ≼-meet-self = SecurityLattice.≼-meet-self 𝓛
  
  ≺-trans
    : ∀ {ℓ₁ ℓ₂ ℓ₃}
    → ¬ (ℓ₂ ≼ ℓ₁)
    → ℓ₂ ≼ ℓ₃
    -----------------
    → ¬ (ℓ₃ ≼ ℓ₁)
  ≺-trans = SecurityLattice.≺-trans 𝓛
  join-≼
    : ∀ {ℓ₁ ℓ₂ ℓ}
    → ℓ₁ ⋎ ℓ₂ ≼ ℓ
    --------------------
    → ℓ₁ ≼ ℓ × ℓ₂ ≼ ℓ
  join-≼ = SecurityLattice.join-≼ 𝓛
  join-≼-rev
    : ∀ {ℓ₁ ℓ₂ ℓ}
    → ℓ₁ ≼ ℓ
    → ℓ₂ ≼ ℓ
    --------------------
    → ℓ₁ ⋎ ℓ₂ ≼ ℓ
  join-≼-rev = SecurityLattice.join-≼-rev 𝓛
  
  ≼-join
    : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄}
    → ℓ₁ ≼ ℓ₂
    → ℓ₃ ≼ ℓ₄
    ----------------------
    → ℓ₁ ⋎ ℓ₃ ≼ ℓ₂ ⋎ ℓ₄
  ≼-join = SecurityLattice.≼-join 𝓛
  
  ⋎-swap : ∀ ℓ ℓ' → ℓ ⋎ ℓ' ≡ ℓ' ⋎ ℓ
  ⋎-swap = SecurityLattice.⋎-swap 𝓛
  
  ⋏-swap : ∀ ℓ ℓ' → ℓ ⋏ ℓ' ≡ ℓ' ⋏ ℓ
  ⋏-swap = SecurityLattice.⋏-swap 𝓛
  
  ⋎-refl : ∀ ℓ → ℓ ⋎ ℓ ≡ ℓ
  ⋎-refl = SecurityLattice.⋎-refl 𝓛

  ≼-join-self-r : ∀ {ℓ ℓ'} → ℓ ≼ (ℓ' ⋎ ℓ)
  ≼-join-self-r {ℓ} {ℓ'} rewrite ⋎-swap ℓ' ℓ = ≼-join-self
  
  ≼-meet-self-r : ∀ {ℓ ℓ'} → (ℓ' ⋏ ℓ) ≼ ℓ
  ≼-meet-self-r {ℓ} {ℓ'} rewrite ⋏-swap ℓ' ℓ = ≼-meet-self
  
  infix 5 _⋠_
  _⋠_ : Label → Label → Set
  ℓ ⋠ ℓ' = ¬ (ℓ ≼ ℓ')

  ⋠-trans-l
    : ∀ {ℓ₁ ℓ₂ ℓ₃}
    → ℓ₃ ⋠ ℓ₂
    → ℓ₁ ≼ ℓ₂
    ------------------
    → ℓ₃ ⋠ ℓ₁
  ⋠-trans-l ⋠ℓ ≼ℓ ≼ℓ' = ⋠ℓ (≼-trans ≼ℓ' ≼ℓ)

  ⋠-trans-r
    : ∀ {ℓ₁ ℓ₂ ℓ₃}
    → ℓ₂ ⋠ ℓ₁
    → ℓ₂ ≼ ℓ₃
    ------------------
    → ℓ₃ ⋠ ℓ₁
  ⋠-trans-r ⋠ℓ ≼ℓ ≼ℓ' = ⋠ℓ (≼-trans ≼ℓ ≼ℓ')

  -- open import Util.DecEquiv

  -- instance
  --   LabelDecEquiv : DecEquiv Label
  --   LabelDecEquiv = record { ≡-dec = ≡-dec-label }

open API {{...}} public