open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Common
open import Label.SecurityLattice


module Coercion.Theorems {{𝓛 : Lattice}} where

open import Label.PLabel
open import Label.Precision
open import Type.Type
open import Type.Precision
open import Coercion.CLabel
open import Coercion.Coercion
open import Coercion.MergeAssoc
open import Coercion.Precision

preservation-of-cast-for-coercion-labels
  : ∀ {p p' g P}
  → p 〈 g 〉⇒ p'
  --------------------------------
  → p 〈 to-coe-g-1 g P 〉c⇒ p'
preservation-of-cast-for-coercion-labels = p〈g〉→p〈c〉

cast-preservation-for-coercion-composition
  : ∀ {p p' p'' c₁ c₂ c₃}
  → p 〈 c₁ 〉c⇒ p''
  → p'' 〈 c₂ 〉c⇒ p'
  → c₁ ⨾c c₂ ⇒ c₃
  -----------------------
  → p 〈 c₃ 〉c⇒ p'
cast-preservation-for-coercion-composition = ⊢p⇒p'-merge

associative-property-of-coercion-composition
  : ∀ {c₁ c₂ c₃ c₄ c₅ c' c''}
  → c₁ ⨾c c₂ ⇒ c'
  → c' ⨾c c₃ ⇒ c₄
  → c₁ ⨾c c'' ⇒ c₅
  → c₂ ⨾c c₃ ⇒ c''
  ---------------------
  → c₄ ≡ c₅
associative-property-of-coercion-composition = ⨾c-assoc

dynamic-gradual-guarantee-for-coercion-composition
  : ∀ {c₁ c₂ c₃ c₁' c₂' g₁ g₂ g₃ g₁' g₂' g₃'}
  → ⊢ c₁ ⊑ᶜ c₁' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  → ⊢ c₂ ⊑ᶜ c₂' ⦂ g₂ ⇒ g₃ ⊑ g₂' ⇒ g₃'
  → c₁ ⨾c c₂ ⇒ c₃
  ---------------------------------------------------------------------
  → ∃[ c₃' ] c₁' ⨾c c₂' ⇒ c₃' × ⊢ c₃ ⊑ᶜ c₃' ⦂ g₁ ⇒ g₃ ⊑ g₁' ⇒ g₃'
dynamic-gradual-guarantee-for-coercion-composition = gg-coe

flow-safety-for-coercion-labels
  : ∀ {p p' g g' c}
  → ⊢ c ⦂ g ⇒ g'
  → p 〈 c 〉c⇒ p'
  -------------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
flow-safety-for-coercion-labels = p⇒p'→≼

dynamic-gradual-guarantee-for-coercion-labels
  : ∀ {p₁ p₁' c c' g₁ g₂ g₁' g₂'}
  → ⊢ p₁ ⊑ᵖ p₁' ⦂ g₁ ⊑ᵍ g₁'
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  ----------------------------------------------------------
  → (∀ {p₂}
     → p₁ 〈 c 〉c⇒ p₂
     ----------------------------------------------------------
     → ∃[ p₂' ] p₁' 〈 c' 〉c⇒ p₂' × ⊢ p₂ ⊑ᵖ p₂' ⦂ g₂ ⊑ᵍ g₂')
  × (∀ {P'}
     → p₁' 〈 c' 〉c⇒blame P'
     -----------------------------
     → ∃[ P ] p₁ 〈 c 〉c⇒blame P)
dynamic-gradual-guarantee-for-coercion-labels ⊑p ⊑c
  = gg-cast-coe-1 ⊑p ⊑c , gg-cast-coe-2 ⊑p ⊑c

type-based-classification-for-coercion-labels
  : ∀ {p p' c g g' g''}
  → ⊢ p ⦂ g
  → ⊢ c ⦂ g'' ⇒ g'
  → p 〈 c 〉c⇒ p'
  ------------------------
  → ⊢ p' ⦂ g' × g ≾ g''
type-based-classification-for-coercion-labels = clabel-classification

