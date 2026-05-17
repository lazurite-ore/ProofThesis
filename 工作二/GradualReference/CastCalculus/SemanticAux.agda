open import Data.Nat using (ℕ; suc)
-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; _×_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Function using (flip; _∘_)

open import Label.SecurityLattice

open import Common

module GradualReference.CastCalculus.SemanticAux
  {{𝓛 : Lattice}}
  where

open import Label.PLabel
open import Type.Type
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax

infix 4 _〈_〉C⟶_

data _〈_〉C⟶_ : RawValue 0 → RawCoercion → RawValue 0 → Set where
  rc-unit
    -----------------------------------
    : r-unit 〈 CUnit 〉C⟶ r-unit
  
  rc-bool
    : ∀ {b}
    -----------------------------------
    → r-bool b 〈 CBool 〉C⟶ r-bool b
  
  rc-ref
    : ∀ {o ℓ 𝐜₁ 𝐜₂ 𝐜₃ 𝐜₄ 𝐜₅ 𝐜₆}
    → 𝐜₃ ⨾𝐜 𝐜₁ ⇒ 𝐜₅
    → 𝐜₂ ⨾𝐜 𝐜₄ ⇒ 𝐜₆
    ----------------------------------------------------
    → r-ptr o ℓ 𝐜₁ 𝐜₂ 〈 CRef 𝐜₃ 𝐜₄ 〉C⟶ r-ptr o ℓ 𝐜₅ 𝐜₆
  
  rc-lam
    : ∀ {T t c c₁ c₂ 𝐜₁ 𝐜₂ 𝐜₃ 𝐜₄ 𝐜arg 𝐜ret}
    → 𝐜arg ⨾𝐜 𝐜₁ ⇒ 𝐜₃
    → c ⨾c c₁ ⇒ c₂
    → 𝐜₂ ⨾𝐜 𝐜ret ⇒ 𝐜₄
    --------------------------------------------------------------
    → r-lam c₁ T t 𝐜₁ 𝐜₂ 〈 CLam 𝐜arg c 𝐜ret 〉C⟶ r-lam c₂ T t 𝐜₃ 𝐜₄
  
infix 4 _〈_〉𝐜⟶_

data _〈_〉𝐜⟶_ : Value 0 → Coercion → Value 0 → Set where
  rc-value
    : ∀ {r r' p p' C c}
    → r 〈 C 〉C⟶ r'
    → p 〈 c 〉c⇒ p'
    ------------------------------------
    → r of p 〈 C ofᶜ c 〉𝐜⟶ r' of p'

infix 4 _〈_〉𝐜⟶blame_

data _〈_〉𝐜⟶blame_ : Value 0 → Coercion → BlameLabel → Set where
  rc-blame
    : ∀ {r p C c P}
    → p 〈 c 〉c⇒blame P
    ------------------------------------
    → r of p 〈 C ofᶜ c 〉𝐜⟶blame P

v⇒v'→≼
  : ∀ {r r' p p' 𝐜 T S}
  → ⊢𝐜 𝐜 ⦂ T ⇒ S 
  → (r of p) 〈 𝐜 〉𝐜⟶ (r' of p')
  ------------------------------------
  → ⌊ p ⌋ ≼ ⌊ p' ⌋
v⇒v'→≼ (t-coe _ ⊢c) (rc-value _ p⇒p') = p⇒p'→≼ ⊢c p⇒p'

r⇒r'-cast-det
  : ∀ {C r r₁ r₂}
  → r 〈 C 〉C⟶ r₁
  → r 〈 C 〉C⟶ r₂
  --------------------
  → r₁ ≡ r₂
r⇒r'-cast-det rc-unit rc-unit = refl
r⇒r'-cast-det rc-bool rc-bool = refl
r⇒r'-cast-det (rc-ref x x₁) (rc-ref x₂ x₃)
  with ⨾𝐜-det x x₂ | ⨾𝐜-det x₁ x₃
... | refl | refl = refl
r⇒r'-cast-det (rc-lam x x₁ x₂) (rc-lam x₃ x₄ x₅)
  with ⨾𝐜-det x x₃ | ⨾𝐜-det x₂ x₅ | ⨾c-det x₁ x₄
... | refl | refl | refl = refl

v⇒v'-det
  : ∀ {𝐜 v v₁ v₂}
  → v 〈 𝐜 〉𝐜⟶ v₁
  → v 〈 𝐜 〉𝐜⟶ v₂
  -------------------
  → v₁ ≡ v₂
v⇒v'-det (rc-value r⇒r₁ p⇒p₁) (rc-value r⇒r₂ p⇒p₂)
  with r⇒r'-cast-det r⇒r₁ r⇒r₂ | p⇒p'-det p⇒p₁ p⇒p₂
... | refl | refl = refl
