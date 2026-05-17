open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_)

open import Label.SecurityLattice
open import Common

module GradualReference.CastCalculus.TypeSafeAux
  {{𝓛 : Lattice}}
  where

open import Type.Type
open import Label.PLabel
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.Substitution
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.SemanticAux

private
  variable n : ℕ

⊢value-𝓁-ℓ
  : ∀ {Σ gc r} {ℓ : Label} {R g}
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val (r of 𝓁 ℓ) ⦂ R ofᵀ g
  --------------------------------------------
  → g ≡ l ℓ
⊢value-𝓁-ℓ (t-bool ⊢𝓁) = refl
⊢value-𝓁-ℓ (t-unit ⊢𝓁) = refl
⊢value-𝓁-ℓ (t-ptr o∈Σ ⊢cin ⊢cout ⊢𝓁) = refl
⊢value-𝓁-ℓ (t-lam ⊢t ⊢cin ⊢c ⊢cout ⊢𝓁) = refl

private
  lemma-1 : ∀ {S gc T} → S -[ gc ]→ T ≡ S -[ gc ̃⋎ l ⊥ ]→ T
  lemma-1 {S} {gc} {T} rewrite sym (̃⋎-⊥-i {gc}) = refl

⊢t-app-⊥
  : ∀ {Γ : Context n} {Σ gc t s T S}
  → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ S -[ gc ]→ T ofᵀ l ⊥
  → Γ ⨾ Σ ⨾ gc ⊢ s ⦂ S
  -------------------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ tm-app t s ⦂ T
⊢t-app-⊥ {_} {Γ} {Σ} {gc} {t} {s} {T} {S} ⊢t ⊢s rewrite lemma-1 {S} {gc} {T}
  with t-app ⊢t ⊢s
... | ⊢app
  with T
... | R ofᵀ g rewrite sym (̃⋎-⊥-i {g}) = ⊢app

⊢r⇒r'-pres
  : ∀ {Σ gc r r' p p' R R' g g' C c}
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val (r of p) ⦂ R ofᵀ g
  → ⊢C C ⦂ R ⇒ R'
  → ⊢ c ⦂ g ⇒ g'
  → r 〈 C 〉C⟶ r'
  → p 〈 c 〉c⇒ p'
  ----------------------------------------------
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val (r' of p') ⦂ R' ofᵀ g'
⊢r⇒r'-pres (t-bool _) t-cbool ⊢c rc-bool p⇒p' = t-bool (⊢p⇒p'-pres ⊢c p⇒p')
⊢r⇒r'-pres (t-unit _) t-cunit ⊢c rc-unit p⇒p' = t-unit (⊢p⇒p'-pres ⊢c p⇒p')
⊢r⇒r'-pres (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) (t-cref ⊢cin' ⊢cout') ⊢c (rc-ref ⨾in ⨾out) p⇒p'
  = t-ptr o∈Σ (t-⨾𝐜 ⊢cin' ⊢cin ⨾in) (t-⨾𝐜 ⊢cout ⊢cout' ⨾out) (⊢p⇒p'-pres ⊢c p⇒p')
⊢r⇒r'-pres (t-lam ⊢t ⊢carg ⊢c' ⊢cret _) (t-clam ⊢carg' ⊢c'' ⊢cret') ⊢c (rc-lam ⨾arg ⨾c ⨾ret) p⇒p'
  = t-lam ⊢t (t-⨾𝐜 ⊢carg' ⊢carg ⨾arg) (t-⨾c ⊢c'' ⊢c' ⨾c) (t-⨾𝐜 ⊢cret ⊢cret' ⨾ret) (⊢p⇒p'-pres ⊢c p⇒p')
 
⊢v⇒v'-pres
  : ∀ {Σ gc v v' T S 𝐜}
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val v ⦂ T
  → ⊢𝐜 𝐜 ⦂ T ⇒ S
  → v 〈 𝐜 〉𝐜⟶ v'
  ----------------------------------------------
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val v' ⦂ S
⊢v⇒v'-pres ⊢v (t-coe ⊢C ⊢c) (rc-value r⇒r' p⇒p') = ⊢r⇒r'-pres ⊢v ⊢C ⊢c r⇒r' p⇒p'

v⇒v'-progress
  : ∀ {Σ gc T S 𝐜 v}
  → ∅ ⨾ Σ ⨾ gc ⊢ tm-val v ⦂ T
  → ⊢𝐜 𝐜 ⦂ T ⇒ S
  ------------------------------
  → ∃[ v' ] v 〈 𝐜 〉𝐜⟶ v'
  ⊎ ∃[ P ] v 〈 𝐜 〉𝐜⟶blame P
v⇒v'-progress (t-bool {p = p} x₂) (t-coe t-cbool ⊢c)
  with ⊢p⇒p'-progress p ⊢c
... | inj₂ (_ , blame) = inj₂ (_ , rc-blame blame)
... | inj₁ (_ , succ) = inj₁ (_ , rc-value rc-bool succ)
v⇒v'-progress (t-unit {p = p} _) (t-coe t-cunit ⊢c)
  with ⊢p⇒p'-progress p ⊢c
... | inj₂ (_ , blame) = inj₂ (_ , rc-blame blame)
... | inj₁ (_ , succ) = inj₁ (_ , rc-value rc-unit succ)
v⇒v'-progress (t-ptr {p = p} _ ⊢in ⊢out _) (t-coe (t-cref ⊢in' ⊢out') ⊢c)
  with ⊢p⇒p'-progress p ⊢c
... | inj₂ (_ , blame) = inj₂ (_ , rc-blame blame)
... | inj₁ (_ , succ)
  with ⨾𝐜-progress ⊢in' ⊢in | ⨾𝐜-progress ⊢out ⊢out'
... | _ , m-in , _ | _ , m-out , _
  = inj₁ (_ , rc-value (rc-ref m-in m-out) succ)
v⇒v'-progress (t-lam {p = p} ⊢v ⊢arg ⊢c₁ ⊢ret _) (t-coe (t-clam ⊢arg' ⊢c₁' ⊢ret') ⊢c)
  with ⊢p⇒p'-progress p ⊢c
... | inj₂ (_ , blame) = inj₂ (_ , rc-blame blame)
... | inj₁ (_ , succ)
  with ⨾𝐜-progress ⊢arg' ⊢arg | ⨾𝐜-progress ⊢ret ⊢ret' | merge-progress ⊢c₁' ⊢c₁
... | _ , m-arg , _ | _ , m-ret , _ | _ , m-c , _
  = inj₁ (_ , rc-value (rc-lam m-arg m-c m-ret) succ)
  