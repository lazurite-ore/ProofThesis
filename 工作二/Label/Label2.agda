open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Label.SecurityLattice

module Label.Label2 where

data Label : Set where
  L M₁ M₂ H : Label


≡-dec : ∀ (ℓ₁ ℓ₂ : Label) → Dec (ℓ₁ ≡ ℓ₂)
≡-dec L L = yes refl
≡-dec L M₁ = no λ ()
≡-dec L M₂ = no λ ()
≡-dec L H = no λ ()
≡-dec M₁ L = no λ ()
≡-dec M₁ M₁ = yes refl
≡-dec M₁ M₂ = no λ ()
≡-dec M₁ H = no λ ()
≡-dec M₂ L = no λ ()
≡-dec M₂ M₁ = no λ ()
≡-dec M₂ M₂ = yes refl
≡-dec M₂ H = no λ ()
≡-dec H L = no λ ()
≡-dec H M₁ = no λ ()
≡-dec H M₂ = no λ ()
≡-dec H H = yes refl

⊥ : Label
⊥ = L

⊤ : Label
⊤ = H


data _≼_ : Label → Label → Set where
  L≼L : L ≼ L
  L≼M₁ : L ≼ M₁
  L≼M₂ : L ≼ M₂
  L≼H : L ≼ H
  M₁≼M₁ : M₁ ≼ M₁
  M₂≼M₂ : M₂ ≼ M₂
  M₁≼H : M₁ ≼ H
  M₂≼H : M₂ ≼ H
  H≼H : H ≼ H

⊥≼∙ : ∀ {ℓ} → ⊥ ≼ ℓ
⊥≼∙ {L} = L≼L
⊥≼∙ {M₁} = L≼M₁
⊥≼∙ {M₂} = L≼M₂
⊥≼∙ {H} = L≼H

∙≼⊤ : ∀ {ℓ} → ℓ ≼ ⊤
∙≼⊤ {L} = L≼H
∙≼⊤ {M₁} = M₁≼H
∙≼⊤ {M₂} = M₂≼H
∙≼⊤ {H} = H≼H

≼-refl : ∀ {ℓ} → ℓ ≼ ℓ
≼-refl {L} = L≼L
≼-refl {M₁} = M₁≼M₁
≼-refl {M₂} = M₂≼M₂
≼-refl {H} = H≼H

≼-anti-symm
  : ∀ {ℓ₁ ℓ₂}
  → ℓ₁ ≼ ℓ₂
  → ℓ₂ ≼ ℓ₁
  ------------
  → ℓ₁ ≡ ℓ₂
≼-anti-symm L≼L L≼L = refl
≼-anti-symm M₁≼M₁ M₁≼M₁ = refl
≼-anti-symm M₂≼M₂ M₂≼M₂ = refl
≼-anti-symm H≼H H≼H = refl

≼-trans
  : ∀ {ℓ₁ ℓ₂ ℓ₃}
  → ℓ₁ ≼ ℓ₂
  → ℓ₂ ≼ ℓ₃
  ------------
  → ℓ₁ ≼ ℓ₃
≼-trans L≼L L≼L = L≼L
≼-trans L≼L L≼H = L≼H
≼-trans L≼L L≼M₁ = L≼M₁
≼-trans L≼L L≼M₂ = L≼M₂
≼-trans L≼H H≼H = L≼H
≼-trans H≼H H≼H = H≼H
≼-trans L≼M₁ M₁≼M₁ = L≼M₁
≼-trans L≼M₁ M₁≼H = L≼H
≼-trans M₁≼M₁ M₁≼M₁ = M₁≼M₁
≼-trans M₁≼M₁ M₁≼H = M₁≼H
≼-trans M₁≼H H≼H = M₁≼H
≼-trans L≼M₂ M₂≼M₂ = L≼M₂
≼-trans L≼M₂ M₂≼H = L≼H
≼-trans M₂≼M₂ M₂≼M₂ = M₂≼M₂
≼-trans M₂≼M₂ M₂≼H = M₂≼H
≼-trans M₂≼H H≼H = M₂≼H

≼-dec : ∀ ℓ₁ ℓ₂ → Dec (ℓ₁ ≼ ℓ₂)
≼-dec L L = yes ≼-refl
≼-dec L M₁ = yes L≼M₁
≼-dec L M₂ = yes L≼M₂
≼-dec L H = yes L≼H
≼-dec M₁ L = no λ ()
≼-dec M₁ M₁ = yes ≼-refl
≼-dec M₁ M₂ = no λ ()
≼-dec M₁ H = yes M₁≼H
≼-dec M₂ L = no λ ()
≼-dec M₂ M₁ = no λ ()
≼-dec M₂ M₂ = yes ≼-refl
≼-dec M₂ H = yes M₂≼H
≼-dec H L = no λ ()
≼-dec H M₁ = no λ ()
≼-dec H M₂ = no λ ()
≼-dec H H = yes ≼-refl

_⋎_ : Label → Label → Label
L ⋎ L = L
L ⋎ M₁ = M₁
L ⋎ M₂ = M₂
L ⋎ H = H
M₁ ⋎ L = M₁
M₁ ⋎ M₁ = M₁
M₁ ⋎ M₂ = H
M₁ ⋎ H = H
M₂ ⋎ L = M₂
M₂ ⋎ M₁ = H
M₂ ⋎ M₂ = M₂
M₂ ⋎ H = H
H ⋎ L = H
H ⋎ M₁ = H
H ⋎ M₂ = H
H ⋎ H = H

_⋏_ : Label → Label → Label
L ⋏ L = L
L ⋏ M₁ = L
L ⋏ M₂ = L
L ⋏ H = L
M₁ ⋏ L = L
M₁ ⋏ M₁ = M₁
M₁ ⋏ M₂ = L
M₁ ⋏ H = M₁
M₂ ⋏ L = L
M₂ ⋏ M₁ = L
M₂ ⋏ M₂ = M₂
M₂ ⋏ H = M₂
H ⋏ L = L
H ⋏ M₁ = M₁
H ⋏ M₂ = M₂
H ⋏ H = H

⊤⋎∙ : ∀ {ℓ} → ⊤ ⋎ ℓ ≡ ⊤
⊤⋎∙ {L} = refl
⊤⋎∙ {M₁} = refl
⊤⋎∙ {M₂} = refl
⊤⋎∙ {H} = refl

∙⋎⊤ : ∀ {ℓ} → ℓ ⋎ ⊤ ≡ ⊤
∙⋎⊤ {L} = refl
∙⋎⊤ {M₁} = refl
∙⋎⊤ {M₂} = refl
∙⋎⊤ {H} = refl

∙⋏⊥ : ∀ {ℓ} → ℓ ⋏ ⊥ ≡ ⊥
∙⋏⊥ {L} = refl
∙⋏⊥ {M₁} = refl
∙⋏⊥ {M₂} = refl
∙⋏⊥ {H} = refl

⊥⋏∙ : ∀ {ℓ} → ⊥ ⋏ ℓ ≡ ⊥
⊥⋏∙ {L} = refl
⊥⋏∙ {M₁} = refl
⊥⋏∙ {M₂} = refl
⊥⋏∙ {H} = refl

⊥⋎∙ : ∀ {ℓ} → ⊥ ⋎ ℓ ≡ ℓ
⊥⋎∙ {L} = refl
⊥⋎∙ {M₁} = refl
⊥⋎∙ {M₂} = refl
⊥⋎∙ {H} = refl

∙⋎⊥ : ∀ {ℓ} → ℓ ⋎ ⊥ ≡ ℓ
∙⋎⊥ {L} = refl
∙⋎⊥ {M₁} = refl
∙⋎⊥ {M₂} = refl
∙⋎⊥ {H} = refl

≺-trans
  : ∀ {ℓ₁ ℓ₂ ℓ₃}
  → ¬ (ℓ₂ ≼ ℓ₁)
  → ℓ₂ ≼ ℓ₃
  -----------------
  → ¬ (ℓ₃ ≼ ℓ₁)
≺-trans ℓ₁≺ℓ₂ ℓ₂≼ℓ₃ ℓ₃≼ℓ₁ = ℓ₁≺ℓ₂ (≼-trans ℓ₂≼ℓ₃ ℓ₃≼ℓ₁)

join-≼
  : ∀ {ℓ₁ ℓ₂ ℓ}
  → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
  --------------------
  → ℓ₁ ≼ ℓ × ℓ₂ ≼ ℓ
join-≼ {L} {L} {ℓ} _ = ⊥≼∙ , ⊥≼∙
join-≼ {ℓ₁} {ℓ₂} {H} _ = ∙≼⊤ , ∙≼⊤
join-≼ {L} {M₁} {M₁} _ = ⊥≼∙ , ≼-refl
join-≼ {L} {M₂} {M₂} _ = ⊥≼∙ , ≼-refl
join-≼ {L} {H} {L} ()
join-≼ {M₁} {L} {M₁} _ = ≼-refl , L≼M₁
join-≼ {M₁} {M₁} {M₁} _ = ≼-refl , ≼-refl
join-≼ {M₁} {M₂} {L} ()
join-≼ {M₁} {M₂} {M₁} ()
join-≼ {M₁} {M₂} {M₂} ()
join-≼ {M₁} {H} {M₁} ()
join-≼ {M₁} {H} {M₂} ()
join-≼ {M₂} {L} {M₂} _ = ≼-refl , ⊥≼∙
join-≼ {M₂} {M₁} {L} ()
join-≼ {M₂} {M₁} {M₁} ()
join-≼ {M₂} {M₁} {M₂} ()
join-≼ {M₂} {M₂} {M₂} _ = ≼-refl , ≼-refl
join-≼ {M₂} {H} {L} ()
join-≼ {M₂} {H} {M₁} ()
join-≼ {M₂} {H} {M₂} ()
join-≼ {H} {L} {L} ()
join-≼ {H} {L} {M₁} ()
join-≼ {H} {L} {M₂} ()
join-≼ {H} {M₁} {L} ()
join-≼ {H} {M₁} {M₁} ()
join-≼ {H} {M₁} {M₂} ()
join-≼ {H} {M₂} {L} ()
join-≼ {H} {M₂} {M₁} ()
join-≼ {H} {M₂} {M₂} ()
join-≼ {H} {H} {L} ()
join-≼ {H} {H} {M₁} ()
join-≼ {H} {H} {M₂} ()

join-≼-rev
  : ∀ {ℓ₁ ℓ₂ ℓ}
  → ℓ₁ ≼ ℓ
  → ℓ₂ ≼ ℓ
  --------------------
  → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
join-≼-rev L≼L L≼L = L≼L
join-≼-rev L≼M₁ L≼M₁ = L≼M₁
join-≼-rev L≼M₁ M₁≼M₁ = M₁≼M₁
join-≼-rev L≼M₂ L≼M₂ = L≼M₂
join-≼-rev L≼M₂ M₂≼M₂ = M₂≼M₂
join-≼-rev L≼H L≼H = L≼H
join-≼-rev L≼H H≼H = H≼H
join-≼-rev L≼H M₁≼H = M₁≼H
join-≼-rev L≼H M₂≼H = M₂≼H
join-≼-rev M₁≼M₁ L≼M₁ = M₁≼M₁
join-≼-rev M₁≼M₁ M₁≼M₁ = M₁≼M₁
join-≼-rev M₂≼M₂ L≼M₂ = M₂≼M₂
join-≼-rev M₂≼M₂ M₂≼M₂ = M₂≼M₂
join-≼-rev M₁≼H L≼H = M₁≼H
join-≼-rev M₁≼H M₁≼H = M₁≼H
join-≼-rev M₁≼H M₂≼H = H≼H
join-≼-rev M₁≼H H≼H = H≼H
join-≼-rev M₂≼H L≼H = M₂≼H
join-≼-rev M₂≼H M₁≼H = H≼H
join-≼-rev M₂≼H M₂≼H = M₂≼H
join-≼-rev M₂≼H H≼H = H≼H
join-≼-rev H≼H M₁≼H = H≼H
join-≼-rev H≼H M₂≼H = H≼H
join-≼-rev H≼H L≼H = H≼H
join-≼-rev H≼H H≼H = H≼H

⋎-swap : ∀ ℓ ℓ' → ℓ ⋎ ℓ' ≡ ℓ' ⋎ ℓ
⋎-swap L L = refl
⋎-swap L M₁ = refl
⋎-swap L M₂ = refl
⋎-swap L H = refl
⋎-swap M₁ L = refl
⋎-swap M₁ M₁ = refl
⋎-swap M₁ M₂ = refl
⋎-swap M₁ H = refl
⋎-swap M₂ L = refl
⋎-swap M₂ M₁ = refl
⋎-swap M₂ M₂ = refl
⋎-swap M₂ H = refl
⋎-swap H L = refl
⋎-swap H M₁ = refl
⋎-swap H M₂ = refl
⋎-swap H H = refl

≼-join-self : ∀ {ℓ ℓ'} → ℓ ≼ (ℓ ⋎ ℓ')
≼-join-self {L} {L} = ≼-refl
≼-join-self {L} {M₁} = L≼M₁
≼-join-self {L} {M₂} = L≼M₂
≼-join-self {L} {H} = L≼H
≼-join-self {M₁} {L} = ≼-refl
≼-join-self {M₁} {M₁} = ≼-refl
≼-join-self {M₁} {M₂} = M₁≼H
≼-join-self {M₁} {H} = M₁≼H
≼-join-self {M₂} {L} = ≼-refl
≼-join-self {M₂} {M₁} = M₂≼H
≼-join-self {M₂} {M₂} = ≼-refl
≼-join-self {M₂} {H} = M₂≼H
≼-join-self {H} {L} = ≼-refl
≼-join-self {H} {M₁} = ≼-refl
≼-join-self {H} {M₂} = ≼-refl
≼-join-self {H} {H} = ≼-refl

≼-meet-self : ∀ {ℓ ℓ'} → (ℓ ⋏ ℓ') ≼ ℓ
≼-meet-self {L} {L} = ≼-refl
≼-meet-self {L} {M₁} = ≼-refl
≼-meet-self {L} {M₂} = L≼L
≼-meet-self {L} {H} = ≼-refl
≼-meet-self {M₁} {L} = L≼M₁
≼-meet-self {M₁} {M₁} = ≼-refl
≼-meet-self {M₁} {M₂} = L≼M₁
≼-meet-self {M₁} {H} = ≼-refl
≼-meet-self {M₂} {L} = L≼M₂
≼-meet-self {M₂} {M₁} = L≼M₂
≼-meet-self {M₂} {M₂} = ≼-refl
≼-meet-self {M₂} {H} = ≼-refl
≼-meet-self {H} {L} = L≼H
≼-meet-self {H} {M₁} = M₁≼H
≼-meet-self {H} {M₂} = M₂≼H
≼-meet-self {H} {H} = ≼-refl

≼-join
  : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  → ℓ₁ ≼ ℓ₂
  → ℓ₃ ≼ ℓ₄
  --------------------------
  → (ℓ₁ ⋎ ℓ₃) ≼ (ℓ₂ ⋎ ℓ₄)
≼-join L≼L L≼L = L≼L
≼-join L≼L L≼M₁ = L≼M₁
≼-join L≼L L≼M₂ = L≼M₂
≼-join L≼L L≼H = L≼H
≼-join L≼L M₁≼M₁ = M₁≼M₁
≼-join L≼L M₂≼M₂ = M₂≼M₂
≼-join L≼L M₁≼H = M₁≼H
≼-join L≼L M₂≼H = M₂≼H
≼-join L≼L H≼H = H≼H
≼-join L≼M₁ L≼L = L≼M₁
≼-join L≼M₁ L≼M₁ = L≼M₁
≼-join L≼M₁ L≼M₂ = L≼H
≼-join L≼M₁ L≼H = L≼H
≼-join L≼M₁ M₁≼M₁ = M₁≼M₁
≼-join L≼M₁ M₂≼M₂ = M₂≼H
≼-join L≼M₁ M₁≼H = M₁≼H
≼-join L≼M₁ M₂≼H = M₂≼H
≼-join L≼M₁ H≼H = H≼H
≼-join L≼M₂ L≼L = L≼M₂
≼-join L≼M₂ L≼M₁ = L≼H
≼-join L≼M₂ L≼M₂ = L≼M₂
≼-join L≼M₂ L≼H = L≼H
≼-join L≼M₂ M₁≼M₁ = M₁≼H
≼-join L≼M₂ M₂≼M₂ = M₂≼M₂
≼-join L≼M₂ M₁≼H = M₁≼H
≼-join L≼M₂ M₂≼H = M₂≼H
≼-join L≼M₂ H≼H = H≼H
≼-join L≼H L≼L = L≼H
≼-join L≼H L≼M₁ = L≼H
≼-join L≼H L≼M₂ = L≼H
≼-join L≼H L≼H = L≼H
≼-join L≼H M₁≼M₁ = M₁≼H
≼-join L≼H M₂≼M₂ = M₂≼H
≼-join L≼H M₁≼H = M₁≼H
≼-join L≼H M₂≼H = M₂≼H
≼-join L≼H H≼H = H≼H
≼-join M₁≼M₁ L≼L = M₁≼M₁
≼-join M₁≼M₁ L≼M₁ = M₁≼M₁
≼-join M₁≼M₁ L≼M₂ = M₁≼H
≼-join M₁≼M₁ L≼H = M₁≼H
≼-join M₁≼M₁ M₁≼M₁ = M₁≼M₁
≼-join M₁≼M₁ M₂≼M₂ = H≼H
≼-join M₁≼M₁ M₁≼H = M₁≼H
≼-join M₁≼M₁ M₂≼H = H≼H
≼-join M₁≼M₁ H≼H = H≼H
≼-join M₂≼M₂ L≼L = M₂≼M₂
≼-join M₂≼M₂ L≼M₁ = M₂≼H
≼-join M₂≼M₂ L≼M₂ = M₂≼M₂
≼-join M₂≼M₂ L≼H = M₂≼H
≼-join M₂≼M₂ M₁≼M₁ = H≼H
≼-join M₂≼M₂ M₂≼M₂ = M₂≼M₂
≼-join M₂≼M₂ M₁≼H = H≼H
≼-join M₂≼M₂ M₂≼H = M₂≼H
≼-join M₂≼M₂ H≼H = H≼H
≼-join M₁≼H L≼L = M₁≼H
≼-join M₁≼H L≼M₁ = M₁≼H
≼-join M₁≼H L≼M₂ = M₁≼H
≼-join M₁≼H L≼H = M₁≼H
≼-join M₁≼H M₁≼M₁ = M₁≼H
≼-join M₁≼H M₂≼M₂ = H≼H
≼-join M₁≼H M₁≼H = M₁≼H
≼-join M₁≼H M₂≼H = H≼H
≼-join M₁≼H H≼H = H≼H
≼-join M₂≼H L≼L = M₂≼H
≼-join M₂≼H L≼M₁ = M₂≼H
≼-join M₂≼H L≼M₂ = M₂≼H
≼-join M₂≼H L≼H = M₂≼H
≼-join M₂≼H M₁≼M₁ = H≼H
≼-join M₂≼H M₂≼M₂ = M₂≼H
≼-join M₂≼H M₁≼H = H≼H
≼-join M₂≼H M₂≼H = M₂≼H
≼-join M₂≼H H≼H = H≼H
≼-join H≼H L≼L = H≼H
≼-join H≼H L≼M₁ = H≼H
≼-join H≼H L≼M₂ = H≼H
≼-join H≼H L≼H = H≼H
≼-join H≼H M₁≼M₁ = H≼H
≼-join H≼H M₂≼M₂ = H≼H
≼-join H≼H M₁≼H = H≼H
≼-join H≼H M₂≼H = H≼H
≼-join H≼H H≼H = H≼H

⋏-swap : ∀ ℓ ℓ' → ℓ ⋏ ℓ' ≡ ℓ' ⋏ ℓ
⋏-swap L L = refl
⋏-swap L M₁ = refl
⋏-swap L M₂ = refl
⋏-swap L H = refl
⋏-swap M₁ L = refl
⋏-swap M₁ M₁ = refl
⋏-swap M₁ M₂ = refl
⋏-swap M₁ H = refl
⋏-swap M₂ L = refl
⋏-swap M₂ M₁ = refl
⋏-swap M₂ M₂ = refl
⋏-swap M₂ H = refl
⋏-swap H L = refl
⋏-swap H M₁ = refl
⋏-swap H M₂ = refl
⋏-swap H H = refl

Lattice : SecurityLattice Label
Lattice = record {
  ≡-dec = ≡-dec;
  _≼_ = _≼_;
  ⊥ = L;
  ⊤ = H;
  ⊥≼∙ = ⊥≼∙;
  ∙≼⊤ = ∙≼⊤;
  ≼-refl = ≼-refl;
  ≼-anti-symm = ≼-anti-symm;
  ≼-trans = ≼-trans;
  ≼-dec = ≼-dec;
  _⋎_ = _⋎_;
  _⋏_ = _⋏_;
  ⊤⋎∙ = ⊤⋎∙;
  ∙⋎⊤ = ∙⋎⊤;
  ∙⋏⊥ = ∙⋏⊥;
  ⊥⋏∙ = ⊥⋏∙;
  ⊥⋎∙ = ⊥⋎∙;
  ∙⋎⊥ = ∙⋎⊥;
  ≺-trans = ≺-trans;
  join-≼ = join-≼;
  join-≼-rev = join-≼-rev;
  ⋎-swap = ⋎-swap;
  ≼-join-self = ≼-join-self;
  ≼-meet-self = ≼-meet-self;
  ≼-join = ≼-join;
  ⋏-swap = ⋏-swap
  }