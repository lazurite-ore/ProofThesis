open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_)
open import Data.Product using (_,_; ∃-syntax; _×_)
open import Data.Empty using (⊥-elim)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)

open import Label.SecurityLattice
open import Common

module CastCalculus.Theorems
  {{𝓛 : Lattice}}
  where

open import Type.Type
open import Type.Context
open import Label.PLabel
open import Coercion.CLabel
open import Coercion.Coercion
open import CastCalculus.HeapContext
open import CastCalculus.Syntax
open import CastCalculus.Heap
open import CastCalculus.Typing
open import CastCalculus.HeapTyping
open import CastCalculus.BigStep
open import CastCalculus.SemanticAux
open import CastCalculus.TypeSafeAux
open import CastCalculus.Preservation

private
  variable n : ℕ

preservation
  : ∀ {Σ gc t v T μ μ' pc}
  → Σ ⊢ μ
  → ⊢ pc ⦂ gc
  → ∅ ⨾ Σ ⨾ gc ⊢ t ⦂ T
  → t ∣ μ ∣ pc ⇓ v ∣ μ'
  -----------------------------------------------------------
  → ∃[ Σ' ] (Σ ⊆ Σ') × (Σ' ⊢ μ') × (∅ ⨾ Σ' ⨾ gc ⊢ tm-val v ⦂ T)
preservation = ⇓-preservation
