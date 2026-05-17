open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Common

open import Label.SecurityLattice


module Coercion.CLabel {{ 𝓛 : Lattice }} where

open import Label.PLabel {{ 𝓛 }}

open import Label.Precision {{ 𝓛 }}

data CLabel : Set where
  c⋆ : CLabel
  cp : PLabel → BlameLabel → PLabel → CLabel
  cb : PLabel → BlameLabel → BlameLabel → GLabel → CLabel

infix 4 ⊢_⦂_⇒_

data ⊢_⦂_⇒_ : CLabel → GLabel → GLabel → Set where
  t-c⋆
    ------------------
    : ⊢ c⋆ ⦂ ⋆ ⇒ ⋆
  
  t-cp
    : ∀ {̂p p g g' P}
    → ⌊ ̂p ⌋ ≼ ⌊ p ⌋
    → ⊢ ̂p ⦂ g
    → ⊢ p ⦂ g'
    -----------------------
    → ⊢ cp ̂p P p ⦂ g ⇒ g'
  
  t-cb
    : ∀ {̂p g g' P P'}
    → ⊢ ̂p ⦂ g
    --------------------------
    → ⊢ cb ̂p P P' g' ⦂ g ⇒ g'

infix 4 _〈_〉c⇒_

data _〈_〉c⇒_ : PLabel → CLabel → PLabel → Set where
  〈〉c⇒-⋆
    : ∀ {p}
    -----------------------
    → p 〈 c⋆ 〉c⇒ 𝓅 ⌊ p ⌋
  
  〈〉c⇒-p-p
    : ∀ {p ̂p p' P}
    → ⌊ p ⌋ ≼ ⌊ ̂p ⌋
    -------------------------
    → p 〈 cp ̂p P p' 〉c⇒ p'

infix 4 _〈_〉c⇒blame_

data _〈_〉c⇒blame_ : PLabel → CLabel → BlameLabel → Set where
  
  〈〉c⇒-p-p-blame
    : ∀ {p ̂p p' P}
    → ¬ (⌊ p ⌋ ≼ ⌊ ̂p ⌋)
    ----------------------------
    → p 〈 cp ̂p P p' 〉c⇒blame P
  
  〈〉c⇒-p-b-blame
    : ∀ {p ̂p g P P'}
    → ⌊ p ⌋ ≼ ⌊ ̂p ⌋
    --------------------------------
    → p 〈 cb ̂p P P' g 〉c⇒blame P'
  
  〈〉c⇒-p-b-blame-new
    : ∀ {p ̂p g P P'}
    → ¬ (⌊ p ⌋ ≼ ⌊ ̂p ⌋)
    --------------------------------
    → p 〈 cb ̂p P P' g 〉c⇒blame P
  

infix 6 _⨾c_⇒_

data _⨾c_⇒_ : CLabel → CLabel → CLabel → Set where
  ⨾c-b
    : ∀ { ̂p g g' c P P'}
    → ⊢ c ⦂ g ⇒ g'
    -----------------------------------
    → cb ̂p P P' g ⨾c c ⇒ cb ̂p P P' g'
  
  ⨾c-⋆-b
    : ∀ { ̂p g P P'}
    --------------------------------------------
    → c⋆ ⨾c cb ̂p P P' g ⇒ cb (𝓅 ⌊ ̂p ⌋) P P' g
  
  ⨾c-p-b
    : ∀ {p₁ ̂p₁ ̂p₂ g P₁ P₂ P₃}
    → ⌊ p₁ ⌋ ≼ ⌊ ̂p₂ ⌋
    ------------------------------------------------------
    → cp ̂p₁ P₁ p₁ ⨾c cb ̂p₂ P₂ P₃ g ⇒ cb ̂p₁ P₁ P₃ g
  
  ⨾c-p-b-blame
    : ∀ {p₁ ̂p₁ ̂p₂ g P₁ P₂ P₃}
    → ¬ (⌊ p₁ ⌋ ≼ ⌊ ̂p₂ ⌋)
    ------------------------------------------------------
    → cp ̂p₁ P₁ p₁ ⨾c cb ̂p₂ P₂ P₃ g ⇒ cb ̂p₁ P₁ P₂ g
  
  ⨾c-⋆-⋆
    ------------------
    : c⋆ ⨾c c⋆ ⇒ c⋆
  
  ⨾c-p-⋆
    : ∀ {̂p p P}
    --------------------------------------
    → cp ̂p P p ⨾c c⋆ ⇒ cp ̂p P (𝓅 ⌊ p ⌋)
  
  ⨾c-⋆-p
    : ∀ {̂p p P}
    --------------------------------------
    → c⋆ ⨾c cp ̂p P p ⇒ cp (𝓅 ⌊ ̂p ⌋) P p
  
  ⨾c-p-p
    : ∀ {̂p₁ p₂ ̂p₃ p₄ P₁ P₂}
    → ⌊ p₂ ⌋ ≼ ⌊ ̂p₃ ⌋
    ----------------------------------------------
    → cp ̂p₁ P₁ p₂ ⨾c cp ̂p₃ P₂ p₄ ⇒ cp ̂p₁ P₁ p₄
  
  ⨾c-p-p-blame
    : ∀ {̂p₁ p₂ ̂p₃ p₄ g₄ P₁ P₂}
    → ¬ (⌊ p₂ ⌋ ≼ ⌊ ̂p₃ ⌋)
    → ⊢ p₄ ⦂ g₄
    ------------------------------------------------
    → cp ̂p₁ P₁ p₂ ⨾c cp ̂p₃ P₂ p₄ ⇒ cb ̂p₁ P₁ P₂ g₄


to-coe-g : {g g' : GLabel} → g ≾ g' → BlameLabel → CLabel
to-coe-g {l ℓ} {l ℓ'} _ P = cp (𝓁 ℓ) P (𝓁 ℓ')
to-coe-g {l ℓ} {⋆} _ P = cp (𝓁 ℓ) P (𝓅 ℓ)
to-coe-g {⋆} {l ℓ} _ P = cp (𝓅 ℓ) P (𝓁 ℓ)
to-coe-g {⋆} {⋆} _ P = c⋆

to-coe-g-1 : GLabel → BlameLabel → CLabel
to-coe-g-1 g P = to-coe-g {g} ≾-refl P

⊢to-coe-g
  : ∀ {g g'} {P} (g≾g' : g ≾ g')
  -----------------------------
  → ⊢ to-coe-g g≾g' P ⦂ g ⇒ g'
⊢to-coe-g {l ℓ} {l ℓ'} (≾-l ℓ≼ℓ') = t-cp ℓ≼ℓ' ⊢𝓁 ⊢𝓁
⊢to-coe-g {l ℓ} {⋆} _ = t-cp ≼-refl ⊢𝓁 ⊢𝓅
⊢to-coe-g {⋆} {l ℓ} _ = t-cp ≼-refl ⊢𝓅 ⊢𝓁
⊢to-coe-g {⋆} {⋆} _ = t-c⋆

⊢to-coe-g-1
  : ∀ {g} {P}
  -----------------------------
  → ⊢ to-coe-g-1 g P ⦂ g ⇒ g
⊢to-coe-g-1 {g} {P} = ⊢to-coe-g {g} ≾-refl

t-⨾c
  : ∀ {c c' c'' g₁ g₂ g₃ g₄}
  → ⊢ c ⦂ g₁ ⇒ g₂
  → ⊢ c' ⦂ g₃ ⇒ g₄
  → c ⨾c c' ⇒ c''
  --------------------
  → ⊢ c'' ⦂ g₁ ⇒ g₄

t-⨾c t-c⋆ t-c⋆ ⨾c-⋆-⋆ = t-c⋆
t-⨾c t-c⋆ (t-cp p̂≼p ⊢p̂ ⊢p) ⨾c-⋆-p = t-cp p̂≼p ⊢𝓅 ⊢p
t-⨾c t-c⋆ (t-cb ⊢p̂) ⨾c-⋆-b = t-cb ⊢𝓅
t-⨾c (t-cp p̂≼p ⊢p̂ ⊢p) t-c⋆ ⨾c-p-⋆ = t-cp p̂≼p ⊢p̂ ⊢𝓅
t-⨾c (t-cp p̂≼p ⊢p̂ ⊢p) (t-cp p̂'≼p' ⊢p̂' ⊢p') (⨾c-p-p p≼p̂')
  = t-cp (≼-trans p̂≼p (≼-trans p≼p̂' p̂'≼p')) ⊢p̂ ⊢p'
t-⨾c (t-cp p̂≼p ⊢p̂ ⊢p) (t-cp p̂'≼p' ⊢p̂' ⊢p') (⨾c-p-p-blame ¬p≼p̂' ⊢p'')
  rewrite ⊢p-det ⊢p' ⊢p'' = t-cb ⊢p̂
t-⨾c (t-cp p̂≼p ⊢p̂ ⊢p) (t-cb ⊢p̂') (⨾c-p-b p≼p̂') = t-cb ⊢p̂
t-⨾c (t-cp p̂≼p ⊢p̂ ⊢p) (t-cb ⊢p̂') (⨾c-p-b-blame ¬p≼p̂') = t-cb ⊢p̂
t-⨾c (t-cb ⊢p̂) t-c⋆ (⨾c-b t-c⋆) = t-cb ⊢p̂
t-⨾c (t-cb ⊢p̂) (t-cp _ _ ⊢p) (⨾c-b (t-cp _ _ ⊢p'))
  rewrite ⊢p-det ⊢p ⊢p' = t-cb ⊢p̂
t-⨾c (t-cb ⊢p̂) (t-cb _) (⨾c-b (t-cb _)) = t-cb ⊢p̂

p⇒p'→≼
  : ∀ {p p' g g' c}
  → ⊢ c ⦂ g ⇒ g'
  → p 〈 c 〉c⇒ p'
  -------------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
p⇒p'→≼ t-c⋆ 〈〉c⇒-⋆ = ≼-refl
p⇒p'→≼ (t-cp ≼₁ _ _) (〈〉c⇒-p-p ≼₂) = ≼-trans ≼₂ ≼₁

⊢p⇒p'-pres
  : ∀ {p p' g g' c}
  → ⊢ c ⦂ g ⇒ g'
  → p 〈 c 〉c⇒ p'
  -----------------
  → ⊢ p' ⦂ g'
⊢p⇒p'-pres t-c⋆ 〈〉c⇒-⋆ = ⊢𝓅
⊢p⇒p'-pres (t-cp _ _ ⊢p) (〈〉c⇒-p-p _) = ⊢p

p⇒p'-det
  : ∀ {c p p₁ p₂}
  → p 〈 c 〉c⇒ p₁
  → p 〈 c 〉c⇒ p₂
  -------------------
  → p₁ ≡ p₂
p⇒p'-det 〈〉c⇒-⋆ 〈〉c⇒-⋆ = refl
p⇒p'-det (〈〉c⇒-p-p _) (〈〉c⇒-p-p _) = refl

p⇒p'-det-no-blame
  : ∀ {c p p' P}
  → p 〈 c 〉c⇒ p'
  ------------------------
  → ¬ (p 〈 c 〉c⇒blame P)
p⇒p'-det-no-blame (〈〉c⇒-p-p x) (〈〉c⇒-p-p-blame x₁) = x₁ x

⊢p⇒p'-progress
  : ∀ {g g' c} (p)
  → ⊢ c ⦂ g ⇒ g'
  -----------------
  → ∃[ p' ] p 〈 c 〉c⇒ p'
  ⊎ ∃[ P ] p 〈 c 〉c⇒blame P
⊢p⇒p'-progress p t-c⋆
  with cast-⋆ p
... | _ , p⇒p' , _ , _
  = inj₁ (_ , 〈〉c⇒-⋆)
⊢p⇒p'-progress p (t-cp {̂p = p'} x x₁ x₂)
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = inj₁ (_ , 〈〉c⇒-p-p le)
... | no ge = inj₂ (_ , 〈〉c⇒-p-p-blame ge)
⊢p⇒p'-progress p (t-cb {̂p = p'} _)
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = inj₂ (_ , 〈〉c⇒-p-b-blame le)
... | no ge = inj₂ (_ , 〈〉c⇒-p-b-blame-new ge)

p〈g〉→p〈c〉
  : ∀ {p p' g P}
  → p 〈 g 〉⇒ p'
  --------------------------------
  → p 〈 to-coe-g-1 g P 〉c⇒ p'
p〈g〉→p〈c〉 (〈〉⇒-𝓁-l x) = 〈〉c⇒-p-p x
p〈g〉→p〈c〉 〈〉⇒-𝓁-⋆ = 〈〉c⇒-⋆
p〈g〉→p〈c〉 (〈〉⇒-𝓅-l x) = 〈〉c⇒-p-p x
p〈g〉→p〈c〉 〈〉⇒-𝓅-⋆ = 〈〉c⇒-⋆

⊢p⇒p'-merge
  : ∀ {p p' p'' c₁ c₂ c₃}
  → p 〈 c₁ 〉c⇒ p''
  → p'' 〈 c₂ 〉c⇒ p'
  → c₁ ⨾c c₂ ⇒ c₃
  -----------------------
  → p 〈 c₃ 〉c⇒ p'
⊢p⇒p'-merge 〈〉c⇒-⋆ 〈〉c⇒-⋆ ⨾c-⋆-⋆ = 〈〉c⇒-⋆
⊢p⇒p'-merge 〈〉c⇒-⋆ (〈〉c⇒-p-p x) ⨾c-⋆-p = 〈〉c⇒-p-p x
⊢p⇒p'-merge (〈〉c⇒-p-p x) 〈〉c⇒-⋆ ⨾c-p-⋆ = 〈〉c⇒-p-p x
⊢p⇒p'-merge (〈〉c⇒-p-p x) (〈〉c⇒-p-p x₁) (⨾c-p-p x₂) = 〈〉c⇒-p-p x
⊢p⇒p'-merge (〈〉c⇒-p-p x) (〈〉c⇒-p-p x₁) (⨾c-p-p-blame x₂ x₃) = ⊥-elim (x₂ x₁)

clabel-classification
  : ∀ {p p' c g g' g''}
  → ⊢ p ⦂ g
  → ⊢ c ⦂ g'' ⇒ g'
  → p 〈 c 〉c⇒ p'
  ------------------------
  → ⊢ p' ⦂ g' × g ≾ g''
clabel-classification ⊢p t-c⋆ 〈〉c⇒-⋆ = ⊢𝓅 , ≾-⋆-r
clabel-classification ⊢𝓁 (t-cp x₁ ⊢𝓁 ⊢𝓁) (〈〉c⇒-p-p x) = ⊢𝓁 , ≾-l x
clabel-classification ⊢𝓁 (t-cp x₁ ⊢𝓅 ⊢𝓁) (〈〉c⇒-p-p x) = ⊢𝓁 , ≾-⋆-r
clabel-classification ⊢𝓁 (t-cp x₁ ⊢𝓁 ⊢𝓅) (〈〉c⇒-p-p x) = ⊢𝓅 , ≾-l x
clabel-classification ⊢𝓁 (t-cp x₁ ⊢𝓅 ⊢𝓅) (〈〉c⇒-p-p x) = ⊢𝓅 , ≾-⋆-r
clabel-classification ⊢𝓅 (t-cp x₁ x₂ ⊢𝓁) (〈〉c⇒-p-p x) = ⊢𝓁 , ≾-⋆-l
clabel-classification ⊢𝓅 (t-cp x₁ x₂ ⊢𝓅) (〈〉c⇒-p-p x) = ⊢𝓅 , ≾-⋆-l


⊢c-det
  : ∀ {c g₁ g₂ g₃ g₄}
  → ⊢ c ⦂ g₁ ⇒ g₂
  → ⊢ c ⦂ g₃ ⇒ g₄
  -------------------------
  → g₁ ≡ g₃ × g₂ ≡ g₄
⊢c-det t-c⋆ t-c⋆ = refl , refl
⊢c-det (t-cp _ ⊢p̂ ⊢p) (t-cp _ ⊢p̂' ⊢p')
  rewrite ⊢p-det ⊢p̂ ⊢p̂' | ⊢p-det ⊢p ⊢p' = refl , refl
⊢c-det (t-cb ⊢p) (t-cb ⊢p')
  rewrite ⊢p-det ⊢p ⊢p' = refl , refl


⨾c-det
  : ∀ {c c' c₁ c₂}
  → c ⨾c c' ⇒ c₁
  → c ⨾c c' ⇒ c₂
  -----------------
  → c₁ ≡ c₂
⨾c-det (⨾c-b ⊢c) (⨾c-b ⊢c')
  with ⊢c-det ⊢c ⊢c'
... | refl , refl = refl
⨾c-det ⨾c-⋆-b ⨾c-⋆-b = refl
⨾c-det (⨾c-p-b _) (⨾c-p-b _) = refl
⨾c-det (⨾c-p-b x) (⨾c-p-b-blame x₁) = ⊥-elim (x₁ x)
⨾c-det (⨾c-p-b-blame x) (⨾c-p-b x₁) = ⊥-elim (x x₁)
⨾c-det (⨾c-p-b-blame _) (⨾c-p-b-blame _) = refl
⨾c-det ⨾c-⋆-⋆ ⨾c-⋆-⋆ = refl
⨾c-det ⨾c-p-⋆ ⨾c-p-⋆ = refl
⨾c-det ⨾c-⋆-p ⨾c-⋆-p = refl
⨾c-det (⨾c-p-p _) (⨾c-p-p _) = refl
⨾c-det (⨾c-p-p x) (⨾c-p-p-blame x₁ _) = ⊥-elim (x₁ x)
⨾c-det (⨾c-p-p-blame x _) (⨾c-p-p x₂) = ⊥-elim (x x₂)
⨾c-det (⨾c-p-p-blame _ ⊢p) (⨾c-p-p-blame _ ⊢p')
  rewrite ⊢p-det ⊢p ⊢p' = refl

merge-⋆-c
  : ∀ {c g}
  → ⊢ c ⦂ ⋆ ⇒ g
  ------------------------------------------
  → ∃[ c' ] c⋆ ⨾c c ⇒ c' × ⊢ c' ⦂ ⋆ ⇒ g
merge-⋆-c t-c⋆ = _ , ⨾c-⋆-⋆ , t-c⋆
merge-⋆-c (t-cp p̂≼p _ ⊢p) = _ , ⨾c-⋆-p , t-cp p̂≼p ⊢𝓅 ⊢p
merge-⋆-c (t-cb _) = _ , ⨾c-⋆-b , t-cb ⊢𝓅

merge-c-⋆
  : ∀ {c g}
  → ⊢ c ⦂ g ⇒ ⋆
  ------------------------------------------
  → ∃[ c' ] c ⨾c c⋆ ⇒ c' × ⊢ c' ⦂ g ⇒ ⋆
merge-c-⋆ t-c⋆ = _ , ⨾c-⋆-⋆ , t-c⋆
merge-c-⋆ (t-cp p̂≼p ⊢p̂ _) = _ , ⨾c-p-⋆ , t-cp p̂≼p ⊢p̂ ⊢𝓅
merge-c-⋆ (t-cb ⊢p̂) = _ , ⨾c-b t-c⋆ , t-cb ⊢p̂

merge-b-c
  : ∀ {c p̂ g g' P P'}
  → ⊢ c ⦂ g ⇒ g'
  -------------------------------------------------
  → cb p̂ P P' g ⨾c c ⇒ cb p̂ P P' g'
merge-b-c ⊢c = ⨾c-b ⊢c

merge-c-b
  : ∀ {c g g' g'' p̂ P P'}
  → ⊢ c ⦂ g ⇒ g'
  → ⊢ p̂ ⦂ g'
  -------------------------------------------------------
  → ∃[ c' ] c ⨾c cb p̂ P P' g'' ⇒ c' × ⊢ c' ⦂ g ⇒ g''
merge-c-b t-c⋆ ⊢p̂ = _ , ⨾c-⋆-b , t-cb ⊢𝓅
merge-c-b {p̂ = p'} (t-cp {p = p} ≼p ⊢p̂' x₂) ⊢p̂
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = _ , ⨾c-p-b le , t-cb ⊢p̂'
... | no ge = _ , ⨾c-p-b-blame ge , t-cb ⊢p̂'
merge-c-b (t-cb ⊢p̂') ⊢p̂ = _ , ⨾c-b (t-cb ⊢p̂) , t-cb ⊢p̂'

merge-progress
  : ∀ {c c' g g' g''}
  → ⊢ c ⦂ g ⇒ g'
  → ⊢ c' ⦂ g' ⇒ g''
  ----------------------
  → ∃[ c'' ] c ⨾c c' ⇒ c'' × ⊢ c'' ⦂ g ⇒ g''
merge-progress t-c⋆ ⊢c' = merge-⋆-c ⊢c'
merge-progress ⊢c t-c⋆ = merge-c-⋆ ⊢c
merge-progress ⊢c (t-cb ⊢p̂) = merge-c-b ⊢c ⊢p̂
merge-progress (t-cb ⊢p̂) ⊢c' = _ , merge-b-c ⊢c' , t-cb ⊢p̂
merge-progress (t-cp {p = p₂} p̂≼p ⊢p̂ ⊢p) (t-cp {̂p = p₃} p̂'≼p' ⊢p̂' ⊢p')
  with ≼-dec ⌊ p₂ ⌋ ⌊ p₃ ⌋
... | yes p₂≼p₃ = _ , ⨾c-p-p p₂≼p₃ , t-cp (≼-trans p̂≼p (≼-trans p₂≼p₃ p̂'≼p')) ⊢p̂ ⊢p'
... | no p₃≺p₂ = _ , ⨾c-p-p-blame p₃≺p₂ ⊢p' , t-cb ⊢p̂

merge-pres
  : ∀ {c c' c'' g g' g''}
  → ⊢ c ⦂ g ⇒ g'
  → ⊢ c' ⦂ g' ⇒ g''
  → c ⨾c c' ⇒ c''
  ----------------------
  → ⊢ c'' ⦂ g ⇒ g''
merge-pres ⊢c₁ ⊢c₂ c⨾c with merge-progress ⊢c₁ ⊢c₂
... | _ , c⨾c' , ⊢c₃
  with ⨾c-det c⨾c c⨾c'
... | refl = ⊢c₃