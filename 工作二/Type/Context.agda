open import Data.Nat using (ℕ; suc; zero; _≟_)
open import Data.Maybe
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl)
open import Data.Vec
open import Data.Product using (∃-syntax; _,_; _×_)
open import Level using (Level)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)

open import Label.SecurityLattice
open import Common

module Type.Context {{ 𝓛 : Lattice }} where

open import Type.Type

Context : ℕ → Set
Context n = Vec Type n

private
  variable n : ℕ

∅ : Vec Type 0 
∅ = []

infix 4 _∋_⦂_
_∋_⦂_ : Context n → Var n → Type → Set
Γ ∋ x ⦂ T = Γ [ x ]= T

singleCtx : Type → Vec Type 1
singleCtx T = T ∷ [] 

infixl 5 _⸴_
_⸴_ : Context n → Type → Context (suc n)
Γ ⸴ T = T ∷ Γ

liftΓ : Context n → Var (suc n) → Type → Context (suc n)
liftΓ Γ fzero T = T ∷ Γ
liftΓ (S ∷ Γ) (fsuc x) T = S ∷ liftΓ Γ x T

∋-single-in : ∀ {T} → singleCtx T ∋ fzero ⦂ T
∋-single-in = here

∈Γ-same
  : ∀ {x T T'} {Γ : Context n}
  → Γ ∋ x ⦂ T
  → Γ ∋ x ⦂ T'
  ---------------
  → T ≡ T'
∈Γ-same here here = refl
∈Γ-same (there x) (there y) = ∈Γ-same x y


 