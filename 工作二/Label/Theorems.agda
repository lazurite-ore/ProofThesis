open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Data.Product using (∃-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Maybe
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Function using (case_of_)

open import Label.SecurityLattice

module Label.Theorems {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Label.Precision

flow-safety-for-security-labels
  : ∀ {p p' g'}
  → p 〈 g' 〉⇒ p'
  -------------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
flow-safety-for-security-labels = cast-≼-⌊·⌋

static-gradual-guarantee-for-security-labels
  : ∀ {p p' g}
  → ⊢ p ⦂ g
  → p ⊑ᵖ p'
  ---------------------------------
  → ∃[ g' ] ⊢ p' ⦂ g' × g ⊑ᵍ g'
static-gradual-guarantee-for-security-labels ⊢𝓁 ⊑ᵖ-𝓁 = _ , ⊢𝓁 , ⊑ᵍ-l
static-gradual-guarantee-for-security-labels ⊢𝓁 ⊑ᵖ-𝓁-𝓅 = _ , ⊢𝓅 , ⊑ᵍ-⋆
static-gradual-guarantee-for-security-labels ⊢𝓁 (⊑ᵖ-𝓁-𝓅' _) = _ , ⊢𝓅 , ⊑ᵍ-⋆
static-gradual-guarantee-for-security-labels ⊢𝓅 (⊑ᵖ-𝓅-𝓅' _) = _ , ⊢𝓅 , ⊑ᵍ-⋆

dynamic-gradual-guarantee-for-security-labels
  : ∀ {p₁ p₂ p₁' g₁ g₂}
  → p₁ ⊑ᵖ p₂
  → g₁ ⊑ᵍ g₂
  ---------------------------------------------
  → ( p₁ 〈 g₁ 〉⇒ p₁'
    -------------------------------------------
    → ∃[ p₂' ] p₂ 〈 g₂ 〉⇒ p₂' × p₁' ⊑ᵖ p₂')
  × ( p₂ 〈 g₂ 〉⇒blame
    -------------------------------------------
    → p₁ 〈 g₁ 〉⇒blame)
dynamic-gradual-guarantee-for-security-labels p₁⊑p₂ g₁⊑g₂
  = plabel-gg-1 p₁⊑p₂ g₁⊑g₂ , plabel-gg-3 p₁⊑p₂ g₁⊑g₂
 
type-based-classification-for-security-labels
  : ∀ {p p' g g'}
  → ⊢ p ⦂ g
  → p 〈 g' 〉⇒ p'
  ------------------------
  → ⊢ p' ⦂ g' × g ≾ g'
type-based-classification-for-security-labels = plabel-classification