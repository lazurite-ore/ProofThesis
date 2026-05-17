open import Relation.Binary.PropositionalEquality using (refl; _≡_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Maybe
open import Data.Product

open import Label.SecurityLattice

module Label.GLabel {{ 𝓛 : Lattice }} where

data GLabel : Set where
  l : Label → GLabel
  ⋆ : GLabel

≡-dec-glabel : ∀ (g₁ g₂ : GLabel) → Dec (g₁ ≡ g₂)
≡-dec-glabel (l ℓ₁) (l ℓ₂)
  with ≡-dec ℓ₁ ℓ₂
... | yes refl = yes refl
... | no neq = no λ { refl → neq refl }
≡-dec-glabel (l _) ⋆ = no λ ()
≡-dec-glabel ⋆ (l _) = no λ ()
≡-dec-glabel ⋆ ⋆ = yes refl

infix 5 _≾_

data _≾_ : GLabel → GLabel → Set where
  ≾-⋆-r : ∀ {g} → g ≾ ⋆
  ≾-⋆-l : ∀ {g} → ⋆ ≾ g
  ≾-l  : ∀ {ℓ₁ ℓ₂} → ℓ₁ ≼ ℓ₂ → l ℓ₁ ≾ l ℓ₂

⊥≾∙ : ∀ {g} → l ⊥ ≾ g
⊥≾∙ {l x} = ≾-l ⊥≼∙
⊥≾∙ {⋆} = ≾-⋆-r
 
∙≾⊤ : ∀ {g} → g ≾ l ⊤
∙≾⊤ {l x} = ≾-l ∙≼⊤
∙≾⊤ {⋆} = ≾-⋆-l

≾-refl : ∀ {g} → g ≾ g
≾-refl {⋆}   = ≾-⋆-r
≾-refl {l x} = ≾-l ≼-refl

≾-dec : ∀ g₁ g₂ → Dec (g₁ ≾ g₂)
≾-dec (l ℓ₁) (l ℓ₂) with ≼-dec ℓ₁ ℓ₂
... | yes leq = yes (≾-l leq)
... | no nleq = no λ { (≾-l leq) → nleq leq }
≾-dec (l ℓ₁) ⋆ = yes ≾-⋆-r
≾-dec ⋆ (l ℓ₂) = yes ≾-⋆-l
≾-dec ⋆ ⋆ = yes ≾-⋆-l

infix 5 _∼_

data _∼_ : GLabel → GLabel → Set where
  ∼-⋆-l : ∀ {g} → ⋆ ∼ g
  ∼-⋆-r : ∀ {g} → g ∼ ⋆
  ∼-l : ∀ {ℓ} → l ℓ ∼ l ℓ

_̃⋎_ : GLabel → GLabel → GLabel
l ℓ ̃⋎ l ℓ' = l (ℓ ⋎ ℓ')
l ℓ ̃⋎ ⋆ = ⋆
⋆ ̃⋎ g = ⋆

_̃⋏_ : GLabel → GLabel → GLabel
l ℓ ̃⋏ l ℓ' = l (ℓ ⋏ ℓ')
l ℓ ̃⋏ ⋆ = ⋆
⋆ ̃⋏ g = ⋆

_∧ᵍ_ : GLabel → GLabel → Maybe GLabel
l ℓ₁ ∧ᵍ l ℓ₂ with ≡-dec ℓ₁ ℓ₂
... | yes refl = just (l ℓ₁)
... | no _ = nothing
l ℓ ∧ᵍ ⋆ = just (l ℓ)
⋆ ∧ᵍ l ℓ = just (l ℓ)
⋆ ∧ᵍ ⋆ = just ⋆

∧ᵍ-∼
  : ∀ {g₁ g₂ g}
  → g₁ ∧ᵍ g₂ ≡ just g
  → g₁ ∼ g × g₂ ∼ g
∧ᵍ-∼ {l ℓ₁} {l ℓ₂}
  with ≡-dec ℓ₁ ℓ₂
... | yes refl = λ { refl → ∼-l , ∼-l }
... | no _ = λ ()
∧ᵍ-∼ {l ℓ} {⋆} refl = ∼-l , ∼-⋆-l
∧ᵍ-∼ {⋆} {l ℓ} refl = ∼-⋆-l , ∼-l
∧ᵍ-∼ {⋆} {⋆} refl = ∼-⋆-l , ∼-⋆-l

∼-≾ᵍ
  : ∀ {g₁ g₂}
  → g₁ ∼ g₂
  → g₁ ≾ g₂ × g₂ ≾ g₁
∼-≾ᵍ ∼-⋆-l = ≾-⋆-l , ≾-⋆-r
∼-≾ᵍ ∼-⋆-r = ≾-⋆-r , ≾-⋆-l
∼-≾ᵍ ∼-l = ≾-refl , ≾-refl

̃⋎-⊥
  : ∀ {g} → g ≡ l ⊥ ̃⋎ g
̃⋎-⊥ {l ℓ} rewrite ⊥⋎∙ {ℓ} = refl
̃⋎-⊥ {⋆} = refl

̃⋎-⊥-i
  : ∀ {g} → g ≡ g ̃⋎ l ⊥
̃⋎-⊥-i {l ℓ} rewrite ∙⋎⊥ {ℓ} = refl
̃⋎-⊥-i {⋆} = refl

⋎̃-refl : ∀ {g} → (g  ̃⋎ g) ≡ g
⋎̃-refl {l ℓ} = cong l (⋎-refl ℓ)
  where open import Relation.Binary.PropositionalEquality using (cong)
⋎̃-refl {⋆} = refl

≾-̃⋎
  : ∀ {g₁ g₂ g}
  → g₁ ≾ g
  → g₂ ≾ g
  -----------------
  → g₁ ̃⋎ g₂ ≾ g 
≾-̃⋎ ≾-⋆-r _ = ≾-⋆-r
≾-̃⋎ ≾-⋆-l _ = ≾-⋆-l
≾-̃⋎ (≾-l ℓ₁≼ℓ) ≾-⋆-l = ≾-⋆-l
≾-̃⋎ (≾-l ℓ₁≼ℓ) (≾-l ℓ₂≼ℓ) = ≾-l (join-≼-rev ℓ₁≼ℓ ℓ₂≼ℓ)

≾-̃⋎-self : ∀ {g g'} → g ≾ g ̃⋎ g'
≾-̃⋎-self {⋆} {g'} = ≾-⋆-l
≾-̃⋎-self {l _} {⋆} = ≾-⋆-r
≾-̃⋎-self {l _} {l _} = ≾-l ≼-join-self

≾-̃⋎-self-r : ∀ {g g'} → g ≾ g' ̃⋎ g
≾-̃⋎-self-r {⋆} {g'} = ≾-⋆-l
≾-̃⋎-self-r {l _} {⋆} = ≾-⋆-r
≾-̃⋎-self-r {l _} {l _} = ≾-l ≼-join-self-r

≾-̃⋏-self : ∀ {g g'} → g ̃⋏ g' ≾ g
≾-̃⋏-self {⋆} {g'} = ≾-⋆-r
≾-̃⋏-self {l _} {⋆} = ≾-⋆-l
≾-̃⋏-self {l _} {l _} = ≾-l ≼-meet-self

≾-̃⋏-self-r : ∀ {g g'} → g' ̃⋏ g ≾ g
≾-̃⋏-self-r {⋆} {g'} = ≾-⋆-r
≾-̃⋏-self-r {l _} {⋆} = ≾-⋆-l 
≾-̃⋏-self-r {l _} {l x} = ≾-l ≼-meet-self-r