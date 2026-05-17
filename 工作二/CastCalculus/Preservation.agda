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

module CastCalculus.Preservation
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

private
  variable n : ℕ

⇓-preservation
  : ∀ {Σ gc t v T μ μ' pc}
  → Σ ⊢ μ
  → ⊢ pc ⦂ gc
  → ∅ ⨾ Σ ⨾ gc ⊢ t ⦂ T
  → t ∣ μ ∣ pc ⇓ v ∣ μ'
  -----------------------------------------------------------
  → ∃[ Σ' ] (Σ ⊆ Σ') × (Σ' ⊢ μ') × (∅ ⨾ Σ' ⨾ gc ⊢ tm-val v ⦂ T)

⇓-preservation {Σ} ⊢μ ⊢pc ⊢t b-val = _ , ⊆-refl {Σ} , ⊢μ , ⊢t 

⇓-preservation {Σ} ⊢μ ⊢pc (t-binary ⊢t ⊢s) (b-binary t⇓v s⇓v)
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
... | Σ₁ , ⊆Σ₁ , ⊢μ₁ , t-bool ⊢p₁
  with ⇓-preservation ⊢μ₁ ⊢pc (relax-Σ ⊢s ⊆Σ₁) s⇓v
... | Σ₂ , ⊆Σ₂ , ⊢μ₂ , t-bool ⊢p₂
  = _ , ⊆-trans {Σ} {Σ₁} {Σ₂} ⊆Σ₁ ⊆Σ₂ , ⊢μ₂ , t-bool (⊢-⊔-̃⋎ ⊢p₁ ⊢p₂)

⇓-preservation {Σ} ⊢μ ⊢pc (t-app ⊢t ⊢s) (b-app t⇓v s⇓v₁ v⇒v₁ pc⇒ t₁[v₁]⇓v₂ v₂⇒v₃)
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
... | Σ₁ , ⊆Σ₁ , ⊢μ₁ , t-lam ⊢t₁ ⊢arg ⊢c ⊢ret ⊢p
  using Σ₂ , ⊆Σ₂ , ⊢μ₂ , ⊢v ← ⇓-preservation ⊢μ₁ ⊢pc (relax-Σ ⊢s ⊆Σ₁) s⇓v₁
  using ⊢v₁ ← ⊢v⇒v'-pres ⊢v ⊢arg v⇒v₁
  using ⊢t₁[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢t₁ ⊆Σ₂) (⊢value-any-gc ⊢v₁)
  using Σ₃ , ⊆Σ₃ , ⊢μ₃ , ⊢v₂ ← ⇓-preservation ⊢μ₂ (⊢p⇒p'-pres ⊢c pc⇒) ⊢t₁[v] t₁[v₁]⇓v₂
  using ⊢v₃ ← ⊢v⇒v'-pres ⊢v₂ ⊢ret v₂⇒v₃
  = _ , ⊆-trans {Σ} {Σ₁} {Σ₃} ⊆Σ₁ (⊆-trans {Σ₁} {Σ₂} {Σ₃} ⊆Σ₂ ⊆Σ₃) , ⊢μ₃ , ⊢joinVP (⊢value-any-gc ⊢v₃) ⊢p

⇓-preservation {Σ} ⊢μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-true t⇓v s₁⇓v)
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
... | Σ₁ , ⊆Σ₁ , ⊢μ₁ , t-bool ⊢p
  using Σ₂ , ⊆Σ₂ , ⊢μ₂ , ⊢v ← ⇓-preservation ⊢μ₁ (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₁ ⊆Σ₁) s₁⇓v
  = _ , ⊆-trans {Σ} {Σ₁} {Σ₂} ⊆Σ₁ ⊆Σ₂ , ⊢μ₂ , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p

⇓-preservation {Σ} ⊢μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-false t⇓v s₂⇓v)
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
... | Σ₁ , ⊆Σ₁ , ⊢μ₁ , t-bool ⊢p
  using Σ₂ , ⊆Σ₂ , ⊢μ₂ , ⊢v ← ⇓-preservation ⊢μ₁ (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₂ ⊆Σ₁) s₂⇓v
  = _ , ⊆-trans {Σ} ⊆Σ₁ ⊆Σ₂ , ⊢μ₂ , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p

⇓-preservation {Σ} ⊢μ ⊢pc (t-ref {R = R} ⊢t _) (b-ref {μ₁ = μ₁} {p = p} t⇓v pc⇒)
  using Σ₁ , ⊆Σ₁ , ⊢μ₁ , ⊢v ← ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
    = _
    , ⊆-trans {Σ} ⊆Σ₁ (⊆-new {Σ₁} {μ₁} {R ofᵀ _} ⊢μ₁)
    , ⊢μ-new {μ = μ₁} (⊢value-any-gc ⊢v) ⊢μ₁
    , t-ptr Hereˢ ⊢to-coe-1 ⊢to-coe-1 ⊢𝓁 --t-ptr Hereˢ ⊢to-coe-1 ⊢to-coe-1 (⊢value⇒⊢p ⊢v) ⊢𝓁
  -- where
  --   -- hole : ∥ μ₁ ∥ ⦂ R ofᵀ l ℓ ∈ (Σ₁ [ ∥ μ₁ ∥ ⦂ R ofᵀ l ℓ ])
  --   hole = Hereˢ --new↦⦂ {μ = μ₁} {p = p} ⊢μ₁


⇓-preservation ⊢μ ⊢pc (t-deref ⊢t) (b-deref t⇓o o∈μ v⇒v₁)
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓o
... | _ , ⊆Σ₁ , ⊢μ₁ , t-ptr o∈Σ _ ⊢out ⊢p
  using _ , v∈μ , ⊢v ← ⊢μ₁ o∈Σ
  with ∈μ-det o∈μ v∈μ
... | refl
  using ⊢v₁ ← ⊢v⇒v'-pres ⊢v ⊢out v⇒v₁
  = _ , ⊆Σ₁ , ⊢μ₁ , ⊢joinVP (⊢value-any-gc ⊢v₁) ⊢p

⇓-preservation {Σ} {pc = pc} ⊢μ ⊢pc (t-assign ⊢t ⊢s x x₁) (b-assign t⇓o s⇓v o'∈μ v⇒v₁ pc⊔p≼p')
  with ⇓-preservation ⊢μ ⊢pc ⊢t t⇓o
... | _ , ⊆Σ₁ , ⊢μ₁ , t-ptr {R = R} o∈Σ ⊢in _ _
  using Σ₂ , ⊆Σ₂ , ⊢μ₂ , ⊢v ← ⇓-preservation ⊢μ₁ ⊢pc (relax-Σ ⊢s ⊆Σ₁) s⇓v
  using ⊢v₁ ← ⊢v⇒v'-pres ⊢v ⊢in v⇒v₁
  using _ , o'∈μ' , _ ← ⊢μ₂ (⊆Σ₂ o∈Σ)
  with ∈μ-det o'∈μ o'∈μ'
... | refl
  = _ , ⊆-trans {Σ} ⊆Σ₁ ⊆Σ₂
  , ⊢μ-update (⊢value-any-gc ⊢v₁) ⊢μ₂ (⊆Σ₂ o∈Σ) o'∈μ
  , t-unit ⊢𝓁

⇓-preservation ⊢μ ⊢pc (t-cast ⊢t ⊢𝐜) (b-cast t⇓v v⇒v₁)
  using _ , ⊆Σ₁ , ⊢μ₁ , ⊢v ← ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
  = _ , ⊆Σ₁ , ⊢μ₁ , ⊢v⇒v'-pres ⊢v ⊢𝐜 v⇒v₁

⇓-preservation {Σ} ⊢μ ⊢pc (t-let ⊢t ⊢s) (b-let t⇓v s⇓v₁)
  using _ , ⊆Σ₁ , ⊢μ₁ , ⊢v ← ⇓-preservation ⊢μ ⊢pc ⊢t t⇓v
  using ⊢s[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢s ⊆Σ₁) ⊢v
  using _ , ⊆Σ₂ , ⊢μ₂ , ⊢v₁ ← ⇓-preservation ⊢μ₁ ⊢pc ⊢s[v] s⇓v₁
  = _ , ⊆-trans {Σ} ⊆Σ₁ ⊆Σ₂ , ⊢μ₂ , ⊢v₁
  