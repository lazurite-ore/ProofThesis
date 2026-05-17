open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Data.Product using (∃-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Maybe
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)


open import Label.SecurityLattice

module Label.PLabel {{ 𝓛 : Lattice }} where

open import Label.GLabel {{ 𝓛 }} public

data PLabel : Set where
  𝓁 : Label → PLabel
  𝓅 : Label → PLabel

_⊔_ : PLabel → PLabel → PLabel
𝓁 ℓ ⊔ 𝓁 ℓ' = 𝓁 (ℓ ⋎ ℓ')
𝓁 ℓ ⊔ 𝓅 ℓ' = 𝓅 (ℓ ⋎ ℓ')
𝓅 ℓ ⊔ 𝓁 ℓ' = 𝓅 (ℓ ⋎ ℓ')
𝓅 ℓ ⊔ 𝓅 ℓ' = 𝓅 (ℓ ⋎ ℓ')

⌊_⌋ : PLabel → Label
⌊ 𝓁 ℓ ⌋ = ℓ 
⌊ 𝓅 ℓ ⌋ = ℓ

-- ⌈_⌉ : PLabel → Label
-- ⌈ 𝓁 ℓ ⌉ = ℓ 
-- ⌈ 𝓅 ℓ ⌉ = ℓ

data ⊢_⦂_ : PLabel → GLabel → Set where
  ⊢𝓁 : ∀ {ℓ} → ⊢ 𝓁 ℓ ⦂ l ℓ
  ⊢𝓅 : ∀ {ℓ} → ⊢ 𝓅 ℓ ⦂ ⋆

data _〈_〉⇒_ : PLabel → GLabel → PLabel → Set where
  〈〉⇒-𝓁-l : ∀ {ℓ ℓ'} → ℓ ≼ ℓ' → 𝓁 ℓ 〈 l ℓ' 〉⇒ 𝓁 ℓ'
  〈〉⇒-𝓁-⋆ : ∀ {ℓ} → 𝓁 ℓ 〈 ⋆ 〉⇒ 𝓅 ℓ
  〈〉⇒-𝓅-l : ∀ {ℓ ℓ'} → ℓ ≼ ℓ' → 𝓅 ℓ 〈 l ℓ' 〉⇒ 𝓁 ℓ'
  〈〉⇒-𝓅-⋆ : ∀ {ℓ} → 𝓅 ℓ 〈 ⋆ 〉⇒ 𝓅 ℓ

data _〈_〉⇒blame : PLabel → GLabel → Set where
  〈〉⇒b-𝓁-l : ∀ {ℓ ℓ'} → ¬ ℓ ≼ ℓ' → 𝓁 ℓ 〈 l ℓ' 〉⇒blame
  〈〉⇒b-𝓅-l : ∀ {ℓ ℓ'} → ¬ ℓ ≼ ℓ' → 𝓅 ℓ 〈 l ℓ' 〉⇒blame

cast-det
  : ∀ {p p₁ p₂ g}
  → p 〈 g 〉⇒ p₁
  → p 〈 g 〉⇒ p₂
  ----------------
  → p₁ ≡ p₂
cast-det (〈〉⇒-𝓁-l _) (〈〉⇒-𝓁-l _) = refl
cast-det 〈〉⇒-𝓁-⋆ 〈〉⇒-𝓁-⋆ = refl
cast-det (〈〉⇒-𝓅-l _) (〈〉⇒-𝓅-l _) = refl
cast-det 〈〉⇒-𝓅-⋆ 〈〉⇒-𝓅-⋆ = refl

cast-p≼p
  : ∀ {p p' g}
  → p 〈 g 〉⇒ p'
  -----------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
cast-p≼p (〈〉⇒-𝓁-l x) = x
cast-p≼p 〈〉⇒-𝓁-⋆ = ≼-refl
cast-p≼p (〈〉⇒-𝓅-l x) = x
cast-p≼p 〈〉⇒-𝓅-⋆ = ≼-refl

cast-≼
  : ∀ {p p' ℓ}
  → p 〈 l ℓ 〉⇒ p'
  -----------------
  → ⌊ p ⌋ ≼ ℓ
cast-≼ (〈〉⇒-𝓁-l ℓ≼) = ℓ≼
cast-≼ (〈〉⇒-𝓅-l ℓ≼) = ℓ≼

cast-⋆-≡
  : ∀ {p p'}
  → p 〈 ⋆ 〉⇒ p'
  -----------------
  → ⌊ p ⌋ ≡ ⌊ p' ⌋
cast-⋆-≡ 〈〉⇒-𝓁-⋆ = refl
cast-⋆-≡ 〈〉⇒-𝓅-⋆ = refl

cast-≼-⌊·⌋
  : ∀ {p p' g}
  → p 〈 g 〉⇒ p'
  -----------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
cast-≼-⌊·⌋ (〈〉⇒-𝓁-l ℓ≼) = ℓ≼
cast-≼-⌊·⌋ 〈〉⇒-𝓁-⋆ = ≼-refl
cast-≼-⌊·⌋ (〈〉⇒-𝓅-l ℓ≼) = ℓ≼
cast-≼-⌊·⌋ 〈〉⇒-𝓅-⋆ = ≼-refl

join-≼-⌊·⌋ : ∀ {pc p} → ⌊ pc ⌋ ≼ ⌊ pc ⊔ p ⌋
join-≼-⌊·⌋ {𝓁 ℓ} {𝓁 ℓ'} = ≼-join-self
join-≼-⌊·⌋ {𝓁 ℓ} {𝓅 ℓ'} = ≼-join-self
join-≼-⌊·⌋ {𝓅 ℓ} {𝓁 ℓ'} = ≼-join-self
join-≼-⌊·⌋ {𝓅 ℓ} {𝓅 ℓ'} = ≼-join-self

join-≼-⌊·⌋-r : ∀ {pc p} → ⌊ pc ⌋ ≼ ⌊ p ⊔ pc ⌋
join-≼-⌊·⌋-r {𝓁 ℓ} {𝓁 ℓ'} = ≼-join-self-r
join-≼-⌊·⌋-r {𝓁 ℓ} {𝓅 ℓ'} = ≼-join-self-r
join-≼-⌊·⌋-r {𝓅 ℓ} {𝓁 ℓ'} = ≼-join-self-r
join-≼-⌊·⌋-r {𝓅 ℓ} {𝓅 ℓ'} = ≼-join-self-r

cast-progress
  : ∀ {p g g'}
  → ⊢ p ⦂ g
  → (∃[ p' ] p 〈 g' 〉⇒ p') ⊎ (p 〈 g' 〉⇒blame)
cast-progress {g' = l ℓ'} (⊢𝓁 {ℓ})
  with ≼-dec ℓ ℓ'
... | yes ℓ≼ℓ' = inj₁ (𝓁 ℓ' , 〈〉⇒-𝓁-l ℓ≼ℓ')
... | no ¬ℓ≼ℓ' = inj₂ (〈〉⇒b-𝓁-l ¬ℓ≼ℓ')
cast-progress {g' = l ℓ'} (⊢𝓅 {ℓ})
  with ≼-dec ℓ ℓ'
... | yes ℓ≼ℓ' = inj₁ (𝓁 ℓ' , 〈〉⇒-𝓅-l ℓ≼ℓ')
... | no ¬ℓ≼ℓ' = inj₂ (〈〉⇒b-𝓅-l ¬ℓ≼ℓ')
cast-progress {g' = ⋆} (⊢𝓁 {ℓ}) = inj₁ (𝓅 ℓ , 〈〉⇒-𝓁-⋆)
cast-progress {g' = ⋆} (⊢𝓅 {ℓ}) = inj₁ (𝓅 ℓ , 〈〉⇒-𝓅-⋆)

cast-blame-success
  : ∀ {pc pc' g}
  → pc 〈 g 〉⇒ pc'
  → ¬ pc 〈 g 〉⇒blame
cast-blame-success (〈〉⇒-𝓁-l x) (〈〉⇒b-𝓁-l x₁) = x₁ x
cast-blame-success (〈〉⇒-𝓅-l x) (〈〉⇒b-𝓅-l x₁) = x₁ x


≼≾⇒-≼
  : ∀ {ℓ p p' g'} 
  → ⌊ p ⌋ ≼ ℓ
  → g' ≾ l ℓ
  → p 〈 g' 〉⇒ p'
  ------------------------------------
  → ⌊ p' ⌋ ≼ ℓ
≼≾⇒-≼ {ℓ} {.(𝓁 _)} {.(𝓅 _)} {.⋆} p≼ℓ ≾-⋆-l 〈〉⇒-𝓁-⋆ = p≼ℓ
≼≾⇒-≼ {ℓ} {.(𝓅 _)} {.(𝓅 _)} {.⋆} p≼ℓ ≾-⋆-l 〈〉⇒-𝓅-⋆ = p≼ℓ
≼≾⇒-≼ {ℓ} {.(𝓁 _)} {.(𝓁 _)} {.(l _)} p≼ℓ (≾-l ℓ'≼p) (〈〉⇒-𝓁-l _) = ℓ'≼p
≼≾⇒-≼ {ℓ} {.(𝓅 _)} {.(𝓁 _)} {.(l _)} p≼ℓ (≾-l ℓ'≼p) (〈〉⇒-𝓅-l x₁) = ℓ'≼p


⊢-forall : ∀ p → ∃[ g ] ⊢ p ⦂ g
⊢-forall (𝓁 ℓ) = l ℓ , ⊢𝓁
⊢-forall (𝓅 ℓ) = ⋆ , ⊢𝓅


⊢-⊔-̃⋎
  : ∀ {p₁ p₂} {g₁ g₂ : GLabel}
  → ⊢ p₁ ⦂ g₁
  → ⊢ p₂ ⦂ g₂
  -------------------------
  → ⊢ (p₁ ⊔ p₂) ⦂ (g₁ ̃⋎ g₂)
⊢-⊔-̃⋎ ⊢𝓁 ⊢𝓁 = ⊢𝓁
⊢-⊔-̃⋎ ⊢𝓁 ⊢𝓅 = ⊢𝓅
⊢-⊔-̃⋎ ⊢𝓅 ⊢𝓁 = ⊢𝓅
⊢-⊔-̃⋎ ⊢𝓅 ⊢𝓅 = ⊢𝓅

̃⋎-swap : ∀ g g' → g ̃⋎ g' ≡ g' ̃⋎ g
̃⋎-swap (l ℓ) (l ℓ') = cong l (⋎-swap ℓ ℓ')
̃⋎-swap (l ℓ) ⋆ = refl
̃⋎-swap ⋆ (l ℓ') = refl
̃⋎-swap ⋆ ⋆ = refl

⊔-swap : ∀ p p' → p ⊔ p' ≡ p' ⊔ p
⊔-swap (𝓁 ℓ) (𝓁 ℓ') = cong 𝓁 (⋎-swap ℓ ℓ')
⊔-swap (𝓁 ℓ) (𝓅 ℓ') = cong 𝓅 (⋎-swap ℓ ℓ')
⊔-swap (𝓅 ℓ) (𝓁 ℓ') = cong 𝓅 (⋎-swap ℓ ℓ')
⊔-swap (𝓅 ℓ) (𝓅 ℓ') = cong 𝓅 (⋎-swap ℓ ℓ')



keep-⌊p⌋-⊔-¬≼
  : ∀ {p₁ p₂} {ℓ : Label}
  → ¬ ⌊ p₁ ⌋ ≼ ℓ
  ---------------------
  → ¬ ⌊ p₁ ⊔ p₂ ⌋ ≼ ℓ
keep-⌊p⌋-⊔-¬≼ {𝓁 _} {𝓁 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₁ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼ {𝓁 _} {𝓅 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₁ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼ {𝓅 _} {𝓁 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₁ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼ {𝓅 _} {𝓅 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₁ (join-≼ p₁⊔p₂≼ℓ)) 

keep-⌊p⌋-⊔-¬≼-r
  : ∀ {p₁ p₂} {ℓ : Label}
  → ¬ ⌊ p₂ ⌋ ≼ ℓ
  ---------------------
  → ¬ ⌊ p₁ ⊔ p₂ ⌋ ≼ ℓ
keep-⌊p⌋-⊔-¬≼-r {𝓁 _} {𝓁 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₂ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼-r {𝓁 _} {𝓅 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₂ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼-r {𝓅 _} {𝓁 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₂ (join-≼ p₁⊔p₂≼ℓ))
keep-⌊p⌋-⊔-¬≼-r {𝓅 _} {𝓅 _} ℓ≺p₁ p₁⊔p₂≼ℓ = ℓ≺p₁ (proj₂ (join-≼ p₁⊔p₂≼ℓ)) 

⊔-≼-rev
  : ∀ {p₁ p₂} {ℓ : Label}
  → ⌊ p₁ ⌋ ≼ ℓ
  → ⌊ p₂ ⌋ ≼ ℓ
  ---------------------
  → ⌊ p₁ ⊔ p₂ ⌋ ≼ ℓ
⊔-≼-rev {𝓁 ℓ₁} {𝓁 ℓ₂} p₁≼ℓ p₂≼ℓ = join-≼-rev p₁≼ℓ p₂≼ℓ
⊔-≼-rev {𝓁 ℓ₁} {𝓅 ℓ₂} p₁≼ℓ p₂≼ℓ = join-≼-rev p₁≼ℓ p₂≼ℓ
⊔-≼-rev {𝓅 ℓ₁} {𝓁 ℓ₂} p₁≼ℓ p₂≼ℓ = join-≼-rev p₁≼ℓ p₂≼ℓ
⊔-≼-rev {𝓅 ℓ₁} {𝓅 ℓ₂} p₁≼ℓ p₂≼ℓ = join-≼-rev p₁≼ℓ p₂≼ℓ

⊔-≼
  : ∀ {p₁ p₂} {ℓ : Label}
  → ⌊ p₁ ⊔ p₂ ⌋ ≼ ℓ
  ---------------------
  → ⌊ p₁ ⌋ ≼ ℓ × ⌊ p₂ ⌋ ≼ ℓ
⊔-≼ {𝓁 ℓ₁} {𝓁 ℓ₂} ⊔≼ℓ = join-≼ ⊔≼ℓ
⊔-≼ {𝓁 ℓ₁} {𝓅 ℓ₂} ⊔≼ℓ = join-≼ ⊔≼ℓ
⊔-≼ {𝓅 ℓ₁} {𝓁 ℓ₂} ⊔≼ℓ = join-≼ ⊔≼ℓ
⊔-≼ {𝓅 ℓ₁} {𝓅 ℓ₂} ⊔≼ℓ = join-≼ ⊔≼ℓ

∙⊔⊥ : ∀ {p} → p ⊔ 𝓁 ⊥ ≡ p
∙⊔⊥ {𝓁 ℓ} rewrite ∙⋎⊥ {ℓ} = refl
∙⊔⊥ {𝓅 ℓ} rewrite ∙⋎⊥ {ℓ} = refl

-- ⊔-≼-rev-l
--   : ∀ {p₁ p₂ ℓ}
--   → ¬ (ℓ ≼ ⌊ p₁ ⌋)
--   --------------------------------------
--   → ¬ (ℓ ≼ ⌊ p₁ ⊔ p₂ ⌋)
-- ⊔-≼-rev-l {p₁} {p₂} p₁≺ℓ ℓ≼p₁⊔p₂ = p₁≺ℓ {!   !}

-- ⊔-≼-rev-r
--   : ∀ {p₁ p₂ ℓ}
--   → ¬ (ℓ ≼ ⌊ p₂ ⌋)
--   ---------------------
--   → ¬ (ℓ ≼ ⌊ p₁ ⊔ p₂ ⌋)
-- ⊔-≼-rev-r {p₁} {p₂} p₂≺ℓ ℓ≼p₁⊔p₂ = {!   !}

cast-⊢
  : ∀ {p' p g}
  → p' 〈 g 〉⇒ p
  ----------------
  → ⊢ p ⦂ g
cast-⊢ (〈〉⇒-𝓁-l ℓ≼) = ⊢𝓁
cast-⊢ 〈〉⇒-𝓁-⋆ = ⊢𝓅
cast-⊢ (〈〉⇒-𝓅-l ℓ≼) = ⊢𝓁
cast-⊢ 〈〉⇒-𝓅-⋆ = ⊢𝓅

⊢p-det
  : ∀ {p g₁ g₂}
  → ⊢ p ⦂ g₁
  → ⊢ p ⦂ g₂
  --------------------
  → g₁ ≡ g₂
⊢p-det ⊢𝓁 ⊢𝓁 = refl
⊢p-det ⊢𝓅 ⊢𝓅 = refl

cast-⊢𝓅
  : ∀ {p p'}
  → p 〈 ⋆ 〉⇒ p'
  ----------------------------------------------------------------
  → ⊢ p' ⦂ ⋆ × ⌊ p ⌋ ≡ ⌊ p' ⌋
cast-⊢𝓅 〈〉⇒-𝓁-⋆ = ⊢𝓅 , refl
cast-⊢𝓅 〈〉⇒-𝓅-⋆ = ⊢𝓅 , refl

cast-⋆
  : ∀ (p)
  ----------------------------------------------------------------
  → ∃[ p' ] p 〈 ⋆ 〉⇒ p' × ⊢ p' ⦂ ⋆ × ⌊ p ⌋ ≡ ⌊ p' ⌋
cast-⋆ (𝓁 x) = _ , 〈〉⇒-𝓁-⋆ , ⊢𝓅 , refl
cast-⋆ (𝓅 x) = _ , 〈〉⇒-𝓅-⋆ , ⊢𝓅 , refl

g≡g⋎̃⊥ : ∀ {g} → g ≡ g ̃⋎ l ⊥
g≡g⋎̃⊥ {l ℓ} rewrite ∙⋎⊥ {ℓ} = refl
g≡g⋎̃⊥ {⋆} = refl

⊢plabel : PLabel → GLabel
⊢plabel (𝓁 x) = l x
⊢plabel (𝓅 x) = ⋆

¬≾-l
  : ∀ {g ℓ}
  → ¬ (g ≾ ℓ)
  ----------------------
  → ∃[ ℓ' ] g ≡ l ℓ'
¬≾-l {l ℓ'} ℓ≺g = ℓ' , refl
¬≾-l {⋆} ℓ≺g = ⊥-elim (ℓ≺g ≾-⋆-l)

plabel-classification
  : ∀ {p p' g g'}
  → ⊢ p ⦂ g
  → p 〈 g' 〉⇒ p'
  ------------------------
  → ⊢ p' ⦂ g' × g ≾ g'
plabel-classification ⊢𝓁 (〈〉⇒-𝓁-l x) = ⊢𝓁 , ≾-l x
plabel-classification ⊢𝓁 〈〉⇒-𝓁-⋆ = ⊢𝓅 , ≾-⋆-r
plabel-classification ⊢𝓅 (〈〉⇒-𝓅-l x) = ⊢𝓁 , ≾-⋆-l
plabel-classification ⊢𝓅 〈〉⇒-𝓅-⋆ = ⊢𝓅 , ≾-⋆-r

≡-dec-plabel : ∀ (p p' : PLabel) → Dec (p ≡ p')
≡-dec-plabel (𝓁 x) (𝓁 x₁) with ≡-dec x x₁
... | yes refl = yes refl
... | no ne = no λ { (refl) → ne refl }
≡-dec-plabel (𝓁 x) (𝓅 x₁) = no (λ ()) 
≡-dec-plabel (𝓅 x) (𝓁 x₁) = no (λ ()) 
≡-dec-plabel (𝓅 x) (𝓅 x₁) with ≡-dec x x₁
... | yes refl = yes refl
... | no ne = no λ { (refl) → ne refl }

⊔-same-g
  : ∀ {p₁ p₂ g}
  → ⊢ p₁ ⦂ g
  → ⊢ p₂ ⦂ g
  -------------------------
  → ⊢ (p₁ ⊔ p₂) ⦂ g
⊔-same-g (⊢𝓁 {ℓ}) ⊢𝓁 rewrite ⋎-refl ℓ = ⊢𝓁
⊔-same-g ⊢𝓅 ⊢𝓅 = ⊢𝓅

