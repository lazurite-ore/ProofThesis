open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl)
open import Data.Integer using (ℤ)
open import Data.Float using (Float)
open import Data.Fin using (Fin; punchIn; punchOut) renaming (suc to fsuc; zero to fzero; _≟_ to _≟f_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Data.Unit using (tt) renaming (⊤ to True)
open import Data.Vec
open import Data.Vec.Relation.Unary.All using (All) renaming ([] to []All; _∷_ to _∷All_; map to all-map)
open import Data.List using (List) renaming ([] to []list; _∷_ to _∷list_)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; refl; inspect; [_])
open import Function using (case_of_)
import Level

module ReferenceProperties where

open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import OpenElement {{reference-impl}}
open import PartialPrecision {{reference-impl}}
open import PartialSemantic {{reference-impl}}

open import ReferenceSyntax
open import ReferenceAux
open import ReferenceTyping
open import ReferenceSemantic
open import ReferenceTypeSafe
open import ReferencePrecision
open import ReferenceDGG
open import ReferenceDGG1


dynamic-gradual-guarantee
  : ∀ {Σ Σ' T T' t t' μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  -------------------------------------
  → (∀ {t₁ μ₁}
     → μ ∣ t ⟶ μ₁ ∣ t₁
     -------------------------------------
     → ∃[ Σ₁ ] ∃[ Σ₁' ]
         Σ ⊆ Σ₁ × Σ' ⊆ Σ₁' ×
       ∃[ t₁' ] ∃[ μ₁' ]
           (μ' ∣ t' ⟶ μ₁' ∣ t₁')
         × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
         × (∅ ∣ ∅ ⨾ Σ₁ ∣ Σ₁' ⊢ t₁ ⊑ t₁' ⦂ T ⊑ T'))
  × (  μ' ∣ t' ⟶ᵉ μ' ∣ tm-error
     -------------------------------------
     → μ ∣ t ⟶ᵉ μ ∣ tm-error)
dynamic-gradual-guarantee μ⊑μ' t⊑t' = 
  ( λ step → dgg step μ⊑μ' t⊑t' )
  ,
  ( λ error → dgg1 error μ⊑μ' t⊑t' )
