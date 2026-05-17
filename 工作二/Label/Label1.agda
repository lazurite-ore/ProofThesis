open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Label.IsSecurityLattice

module Label.Label1 where

data Label : Set where
  L H : Label


≡-dec : ∀ (ℓ₁ ℓ₂ : Label) → Dec (ℓ₁ ≡ ℓ₂)
≡-dec L L = yes refl
≡-dec L H = no λ ()
≡-dec H L = no λ ()
≡-dec H H = yes refl

⊥ : Label
⊥ = L

⊤ : Label
⊤ = H


data _≼_ : Label → Label → Set where
  L≼L : L ≼ L
  L≼H : L ≼ H
  H≼H : H ≼ H

⊥≼∙ : ∀ {ℓ} → ⊥ ≼ ℓ
⊥≼∙ {L} = L≼L
⊥≼∙ {H} = L≼H

∙≼⊤ : ∀ {ℓ} → ℓ ≼ ⊤
∙≼⊤ {L} = L≼H
∙≼⊤ {H} = H≼H

≼-refl : ∀ {ℓ} → ℓ ≼ ℓ
≼-refl {L} = L≼L
≼-refl {H} = H≼H

≼-anti-symm
  : ∀ {ℓ₁ ℓ₂}
  → ℓ₁ ≼ ℓ₂
  → ℓ₂ ≼ ℓ₁
  ------------
  → ℓ₁ ≡ ℓ₂
≼-anti-symm L≼L L≼L = refl
≼-anti-symm H≼H H≼H = refl

≼-trans
  : ∀ {ℓ₁ ℓ₂ ℓ₃}
  → ℓ₁ ≼ ℓ₂
  → ℓ₂ ≼ ℓ₃
  ------------
  → ℓ₁ ≼ ℓ₃
≼-trans L≼L L≼L = L≼L
≼-trans L≼L L≼H = L≼H
≼-trans L≼H H≼H = L≼H
≼-trans H≼H H≼H = H≼H

≼-dec : ∀ ℓ₁ ℓ₂ → Dec (ℓ₁ ≼ ℓ₂)
≼-dec L L = yes ≼-refl
≼-dec L H = yes L≼H
≼-dec H L = no λ ()
≼-dec H H = yes ≼-refl

_⋎_ : Label → Label → Label
L ⋎ L = L
L ⋎ H = H
H ⋎ L = H
H ⋎ H = H

_⋏_ : Label → Label → Label
L ⋏ L = L
L ⋏ H = L
H ⋏ L = L
H ⋏ H = H

⊤⋎∙ : ∀ {ℓ} → ⊤ ⋎ ℓ ≡ ⊤
⊤⋎∙ {L} = refl
⊤⋎∙ {H} = refl

∙⋎⊤ : ∀ {ℓ} → ℓ ⋎ ⊤ ≡ ⊤
∙⋎⊤ {L} = refl
∙⋎⊤ {H} = refl

∙⋏⊥ : ∀ {ℓ} → ℓ ⋏ ⊥ ≡ ⊥
∙⋏⊥ {L} = refl
∙⋏⊥ {H} = refl

⊥⋏∙ : ∀ {ℓ} → ⊥ ⋏ ℓ ≡ ⊥
⊥⋏∙ {L} = refl
⊥⋏∙ {H} = refl

⊥⋎∙ : ∀ {ℓ} → ⊥ ⋎ ℓ ≡ ℓ
⊥⋎∙ {L} = refl
⊥⋎∙ {H} = refl

∙⋎⊥ : ∀ {ℓ} → ℓ ⋎ ⊥ ≡ ℓ
∙⋎⊥ {L} = refl
∙⋎⊥ {H} = refl

≼-join-self : ∀ {ℓ ℓ'} → ℓ ≼ (ℓ ⋎ ℓ')
≼-join-self {L} {L} = L≼L
≼-join-self {L} {H} = L≼H
≼-join-self {H} {L} = H≼H
≼-join-self {H} {H} = H≼H

≼-meet-self : ∀ {ℓ ℓ'} → (ℓ ⋏ ℓ') ≼ ℓ
≼-meet-self {L} {L} = L≼L
≼-meet-self {L} {H} = L≼L
≼-meet-self {H} {L} = L≼H
≼-meet-self {H} {H} = H≼H

≺-trans
  : ∀ {ℓ₁ ℓ₂ ℓ₃}
  → ¬ (ℓ₂ ≼ ℓ₁)
  → ℓ₂ ≼ ℓ₃
  -----------------
  → ¬ (ℓ₃ ≼ ℓ₁)
≺-trans ℓ₁≺ℓ₂ L≼L ℓ₃≼ℓ₁ = ℓ₁≺ℓ₂ ℓ₃≼ℓ₁
≺-trans ℓ₁≺ℓ₂ L≼H H≼H = ℓ₁≺ℓ₂ L≼H
≺-trans ℓ₁≺ℓ₂ H≼H H≼H = ℓ₁≺ℓ₂ H≼H

join-≼
  : ∀ {ℓ₁ ℓ₂ ℓ}
  → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
  --------------------
  → ℓ₁ ≼ ℓ × ℓ₂ ≼ ℓ
join-≼ {L} {L} {ℓ} _ = ⊥≼∙ , ⊥≼∙
join-≼ {L} {H} {H} _ = ⊥≼∙ , H≼H
join-≼ {H} {L} {H} _ = H≼H , ⊥≼∙
join-≼ {H} {H} {H} _ = H≼H , H≼H

join-≼-rev
  : ∀ {ℓ₁ ℓ₂ ℓ}
  → ℓ₁ ≼ ℓ
  → ℓ₂ ≼ ℓ
  --------------------
  → (ℓ₁ ⋎ ℓ₂) ≼ ℓ
join-≼-rev L≼L L≼L = L≼L
join-≼-rev L≼H L≼H = L≼H
join-≼-rev L≼H H≼H = H≼H
join-≼-rev H≼H L≼H = H≼H
join-≼-rev H≼H H≼H = H≼H

⋎-swap : ∀ ℓ ℓ' → ℓ ⋎ ℓ' ≡ ℓ' ⋎ ℓ
⋎-swap L L = refl
⋎-swap L H = refl
⋎-swap H L = refl
⋎-swap H H = refl

⋏-swap : ∀ ℓ ℓ' → ℓ ⋏ ℓ' ≡ ℓ' ⋏ ℓ
⋏-swap L L = refl
⋏-swap L H = refl
⋏-swap H L = refl
⋏-swap H H = refl

≼-join
  : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄}
  → ℓ₁ ≼ ℓ₂
  → ℓ₃ ≼ ℓ₄
  --------------------------
  → (ℓ₁ ⋎ ℓ₃) ≼ (ℓ₂ ⋎ ℓ₄)
≼-join L≼L L≼L = L≼L
≼-join L≼L L≼H = L≼H
≼-join L≼L H≼H = H≼H
≼-join L≼H L≼L = L≼H
≼-join L≼H L≼H = L≼H
≼-join L≼H H≼H = H≼H
≼-join H≼H L≼L = H≼H
≼-join H≼H L≼H = H≼H
≼-join H≼H H≼H = H≼H

import Level

Lattice : SecurityLattice Level.zero Level.zero
Lattice = record {
  Label = Label;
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
  ≼-join-self = ≼-join-self;
  ≼-meet-self = ≼-meet-self;
  ≺-trans = ≺-trans;
  join-≼ = join-≼;
  join-≼-rev = join-≼-rev;
  ⋎-swap = ⋎-swap;
  ⋏-swap = ⋏-swap;
  ≼-join = ≼-join
  }
  