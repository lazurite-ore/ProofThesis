open import Data.Nat using (ℕ; _≟_)
open import Data.Fin using (Fin)
open import Data.Bool renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_; _≟_ to _≟ᵇ_)
open import Data.List
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Maybe
open import Data.Product using (∃-syntax; _,_; _×_)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Function using (case_of_)

module Common where

Addr : Set
Addr = ℕ

find' : ∀ {K V : Set} → (∀ (k₁ k₂ : K) → Dec (k₁ ≡ k₂)) → List (K × V) → K → Maybe V
find' _≟_ [] _ = nothing
find' _≟_ ( (k₀ , v₀) ∷ l) k =
  case k ≟ k₀ of λ where
    (yes _) → just v₀
    (no  _) → find' _≟_ l k

find-maybe : ∀ {a : Set} → ℕ → List (ℕ × a) → Maybe a
find-maybe x [] = nothing
find-maybe x ((y , b) ∷ Γ) with (x ≟ y)
... | yes _ = just b
... | no _ = find-maybe x Γ

_∈dom_ : ∀ {a} {A : Set a} → Addr → List (Addr × A) → Set _
o ∈dom ls = Any (λ { ( o' , _ ) → o ≡ o' }) ls

Var :  ℕ → Set
Var n = Fin n

data Op : Set where
  ∨ ∧ : Op

_⟦_⟧_ : 𝔹 → Op → 𝔹 → 𝔹
b₁ ⟦ ∨ ⟧ b₂ = b₁ ∨𝔹 b₂
b₁ ⟦ ∧ ⟧ b₂ = b₁ ∧𝔹 b₂

data BlameLabel : Set where
  pos : ℕ → BlameLabel
  neg : ℕ → BlameLabel
  eff : ℕ → BlameLabel