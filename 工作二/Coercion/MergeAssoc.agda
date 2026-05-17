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


module Coercion.MergeAssoc {{ 𝓛 : Lattice }} where

open import Label.PLabel {{𝓛}}
open import Label.Precision {{𝓛}}
open import Coercion.CLabel {{𝓛}}


⨾c-assoc
  : ∀ {c₁ c₂ c₃ c₄ c₅ c' c''}
  → c₁ ⨾c c₂ ⇒ c'
  → c' ⨾c c₃ ⇒ c₄
  → c₁ ⨾c c'' ⇒ c₅
  → c₂ ⨾c c₃ ⇒ c''
  ---------------------
  → c₄ ≡ c₅
⨾c-assoc (⨾c-b (t-cb _)) (⨾c-b ⊢c₃) (⨾c-b (t-cb _)) (⨾c-b ⊢c₃')
  with ⊢c-det ⊢c₃ ⊢c₃'
... | refl , refl = refl
⨾c-assoc (⨾c-b t-c⋆) (⨾c-b (t-cb _)) (⨾c-b (t-cb _)) ⨾c-⋆-b = refl
⨾c-assoc (⨾c-b _) (⨾c-b (t-cb _)) (⨾c-b (t-cb _)) (⨾c-p-b _) = refl
⨾c-assoc (⨾c-b _) (⨾c-b (t-cb _)) (⨾c-b (t-cb _)) (⨾c-p-b-blame _) = refl
⨾c-assoc (⨾c-b _) (⨾c-b t-c⋆) (⨾c-b t-c⋆) ⨾c-⋆-⋆ = refl
⨾c-assoc (⨾c-b _) (⨾c-b t-c⋆) (⨾c-b (t-cp _ _ ⊢𝓅)) ⨾c-p-⋆ = refl
⨾c-assoc (⨾c-b _) (⨾c-b (t-cp _ _ ⊢p)) (⨾c-b (t-cp _ _ ⊢p')) ⨾c-⋆-p rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc (⨾c-b _) (⨾c-b (t-cp _ _ ⊢p)) (⨾c-b (t-cp _ _ ⊢p')) (⨾c-p-p _) rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc (⨾c-b _) (⨾c-b (t-cp _ _ ⊢p)) (⨾c-b (t-cb _)) (⨾c-p-p-blame _ ⊢p') rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc ⨾c-⋆-b (⨾c-b ⊢c₃) ⨾c-⋆-b (⨾c-b ⊢c₃')
  with ⊢c-det ⊢c₃ ⊢c₃'
... | refl , refl = refl
⨾c-assoc (⨾c-p-b _) (⨾c-b ⊢c₃) (⨾c-p-b _) (⨾c-b ⊢c₃')
  with ⊢c-det ⊢c₃ ⊢c₃'
... | refl , refl = refl
⨾c-assoc (⨾c-p-b x) (⨾c-b _) (⨾c-p-b-blame x₁) (⨾c-b _) = ⊥-elim (x₁ x)
⨾c-assoc (⨾c-p-b-blame x) (⨾c-b _) (⨾c-p-b x₂) (⨾c-b _) = ⊥-elim (x x₂)
⨾c-assoc (⨾c-p-b-blame _) (⨾c-b ⊢c₃) (⨾c-p-b-blame _) (⨾c-b ⊢c₃')
  with ⊢c-det ⊢c₃ ⊢c₃'
... | refl , refl = refl
⨾c-assoc ⨾c-⋆-⋆ ⨾c-⋆-b ⨾c-⋆-b ⨾c-⋆-b = refl
⨾c-assoc ⨾c-⋆-⋆ ⨾c-⋆-⋆ ⨾c-⋆-⋆ ⨾c-⋆-⋆ = refl
⨾c-assoc ⨾c-⋆-⋆ ⨾c-⋆-p ⨾c-⋆-p ⨾c-⋆-p = refl
⨾c-assoc ⨾c-p-⋆ (⨾c-p-b _) (⨾c-p-b _) ⨾c-⋆-b = refl
⨾c-assoc ⨾c-p-⋆ (⨾c-p-b x) (⨾c-p-b-blame x₁) ⨾c-⋆-b = ⊥-elim (x₁ x)
⨾c-assoc ⨾c-p-⋆ (⨾c-p-b-blame x) (⨾c-p-b x₁) ⨾c-⋆-b = ⊥-elim (x x₁)
⨾c-assoc ⨾c-p-⋆ (⨾c-p-b-blame _) (⨾c-p-b-blame _) ⨾c-⋆-b = refl
⨾c-assoc ⨾c-p-⋆ ⨾c-p-⋆ ⨾c-p-⋆ ⨾c-⋆-⋆ = refl
⨾c-assoc ⨾c-p-⋆ (⨾c-p-p x) (⨾c-p-p x₁) ⨾c-⋆-p = refl
⨾c-assoc ⨾c-p-⋆ (⨾c-p-p x) (⨾c-p-p-blame x₁ _) ⨾c-⋆-p = ⊥-elim (x₁ x)
⨾c-assoc ⨾c-p-⋆ (⨾c-p-p-blame x _) (⨾c-p-p x₂) ⨾c-⋆-p = ⊥-elim (x x₂)
⨾c-assoc ⨾c-p-⋆ (⨾c-p-p-blame _ ⊢p) (⨾c-p-p-blame _ ⊢p') ⨾c-⋆-p rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc ⨾c-⋆-p (⨾c-p-b _) ⨾c-⋆-b (⨾c-p-b _) = refl
⨾c-assoc ⨾c-⋆-p (⨾c-p-b x) ⨾c-⋆-b (⨾c-p-b-blame x₁) = ⊥-elim (x₁ x)
⨾c-assoc ⨾c-⋆-p (⨾c-p-b-blame x) ⨾c-⋆-b (⨾c-p-b x₁) = ⊥-elim (x x₁)
⨾c-assoc ⨾c-⋆-p (⨾c-p-b-blame _) ⨾c-⋆-b (⨾c-p-b-blame _) = refl
⨾c-assoc ⨾c-⋆-p ⨾c-p-⋆ ⨾c-⋆-p ⨾c-p-⋆ = refl
⨾c-assoc ⨾c-⋆-p (⨾c-p-p x) ⨾c-⋆-b (⨾c-p-p-blame x₁ _) = ⊥-elim (x₁ x)
⨾c-assoc ⨾c-⋆-p (⨾c-p-p _) ⨾c-⋆-p (⨾c-p-p _) = refl
⨾c-assoc ⨾c-⋆-p (⨾c-p-p-blame _ ⊢p) ⨾c-⋆-b (⨾c-p-p-blame _ ⊢p') rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc ⨾c-⋆-p (⨾c-p-p-blame x _) ⨾c-⋆-p (⨾c-p-p x₂) = ⊥-elim (x x₂)
⨾c-assoc (⨾c-p-p _) (⨾c-p-b _) (⨾c-p-b _) (⨾c-p-b _) = refl
⨾c-assoc (⨾c-p-p _) (⨾c-p-b x₁) (⨾c-p-b _) (⨾c-p-b-blame x₃) = ⊥-elim (x₃ x₁)
⨾c-assoc (⨾c-p-p x) (⨾c-p-b _) (⨾c-p-b-blame x₂) (⨾c-p-b _) = ⊥-elim (x₂ x)
⨾c-assoc (⨾c-p-p _) (⨾c-p-b x₁) (⨾c-p-b-blame _) (⨾c-p-b-blame x₃) = ⊥-elim (x₃ x₁)
⨾c-assoc (⨾c-p-p _) (⨾c-p-b-blame x₁) (⨾c-p-b _) (⨾c-p-b x₃) = ⊥-elim (x₁ x₃)
⨾c-assoc (⨾c-p-p _) (⨾c-p-b-blame _) (⨾c-p-b _) (⨾c-p-b-blame _) = refl
⨾c-assoc (⨾c-p-p _) (⨾c-p-b-blame x₁) (⨾c-p-b-blame _) (⨾c-p-b x₃) = ⊥-elim (x₁ x₃)
⨾c-assoc (⨾c-p-p x) (⨾c-p-b-blame _) (⨾c-p-b-blame x₂) (⨾c-p-b-blame _) = ⊥-elim (x₂ x)
⨾c-assoc (⨾c-p-p _) ⨾c-p-⋆ (⨾c-p-p _) ⨾c-p-⋆ = refl
⨾c-assoc (⨾c-p-p x) ⨾c-p-⋆ (⨾c-p-p-blame x₁ _) ⨾c-p-⋆ = ⊥-elim (x₁ x)
⨾c-assoc (⨾c-p-p x) (⨾c-p-p x₁) (⨾c-p-b _) (⨾c-p-p-blame x₃ _) = ⊥-elim (x₃ x₁)
⨾c-assoc (⨾c-p-p x) (⨾c-p-p _) (⨾c-p-b-blame x₂) (⨾c-p-p-blame _ _) = ⊥-elim (x₂ x)
⨾c-assoc (⨾c-p-p _) (⨾c-p-p _) (⨾c-p-p _) (⨾c-p-p _) = refl
⨾c-assoc (⨾c-p-p x) (⨾c-p-p _) (⨾c-p-p-blame x₂ _) (⨾c-p-p _) = ⊥-elim (x₂ x)
⨾c-assoc (⨾c-p-p _) (⨾c-p-p-blame _ ⊢p) (⨾c-p-b _) (⨾c-p-p-blame _ ⊢p') rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc (⨾c-p-p x) (⨾c-p-p-blame _ _) (⨾c-p-b-blame x₃) (⨾c-p-p-blame _ _) = ⊥-elim (x₃ x)
⨾c-assoc (⨾c-p-p _) (⨾c-p-p-blame x₁ _) (⨾c-p-p _) (⨾c-p-p x₄) = ⊥-elim (x₁ x₄)
⨾c-assoc (⨾c-p-p _) (⨾c-p-p-blame x₁ _) (⨾c-p-p-blame _ _) (⨾c-p-p x₅) = ⊥-elim (x₁ x₅)         
⨾c-assoc (⨾c-p-p-blame x _) (⨾c-b _) (⨾c-p-b x₃) (⨾c-p-b _) = ⊥-elim (x x₃)
⨾c-assoc (⨾c-p-p-blame x _) (⨾c-b _) (⨾c-p-b x₃) (⨾c-p-b-blame _) = ⊥-elim (x x₃)
⨾c-assoc (⨾c-p-p-blame x _) (⨾c-b _) (⨾c-p-b x₃) (⨾c-p-p-blame _ _) = ⊥-elim (x x₃)
⨾c-assoc (⨾c-p-p-blame _ _) (⨾c-b (t-cb _)) (⨾c-p-b-blame _) (⨾c-p-b _) = refl
⨾c-assoc (⨾c-p-p-blame _ _) (⨾c-b (t-cb _)) (⨾c-p-b-blame _) (⨾c-p-b-blame _) = refl
⨾c-assoc (⨾c-p-p-blame _ _) (⨾c-b (t-cp _ _ ⊢p)) (⨾c-p-b-blame _) (⨾c-p-p-blame _ ⊢p') rewrite ⊢p-det ⊢p ⊢p' = refl
⨾c-assoc (⨾c-p-p-blame x _) (⨾c-b _) (⨾c-p-p x₃) ⨾c-p-⋆ = ⊥-elim (x x₃)
⨾c-assoc (⨾c-p-p-blame x _) (⨾c-b _) (⨾c-p-p x₃) (⨾c-p-p _) = ⊥-elim (x x₃)
⨾c-assoc (⨾c-p-p-blame _ _) (⨾c-b t-c⋆) (⨾c-p-p-blame _ ⊢𝓅) ⨾c-p-⋆ = refl
⨾c-assoc (⨾c-p-p-blame _ _) (⨾c-b (t-cp _ _ ⊢p)) (⨾c-p-p-blame _ ⊢p') (⨾c-p-p _) rewrite ⊢p-det ⊢p ⊢p' = refl
