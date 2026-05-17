open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)


open import Label.SecurityLattice


open import Common

module GradualGuarantee.GG2 {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import CastCalculus.Syntax
open import Type.Context
open import Coercion.Coercion
open import Coercion.Precision
open import Label.Precision
open import Type.Precision
open import Type.ContextPrecision
open import CastCalculus.HeapContext
open import CastCalculus.Heap
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.Typing
open import CastCalculus.BigStep
open import CastCalculus.HeapTyping
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.HeapPrecision
open import GradualGuarantee.PrecisionTyping
open import GradualGuarantee.Precision
open import GradualGuarantee.GGAux
open import GradualGuarantee.GG3

private
  variable n : ℕ

gg-2
  : ∀ {Σ Σ' gc gc'} {t t' : Term 0} {T T' err' μ μ' μ₁' pc pc'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ⊢ pc ⊑ᵖ pc' ⦂ gc ⊑ᵍ gc'
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  → t' ∣ μ' ∣ pc' ⇓error err' ∣ μ₁'
  -----------------------------------------------------------
  → ∃[ err ] ∃[ μ₁ ] (t ∣ μ ∣ pc ⇓error err ∣ μ₁)
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-l t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-app-l {t = t} t⇓e
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-r t'⇓λ s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-app-l {t = t} t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  using _ , _ , s⇓e ← gg-2 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓e
  = _ , _ , e-app-r {t = t} t⇓λ s⇓e
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-blame-arg t'⇓λ s'⇓v v'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-app-l {t = t} t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-app-r {t = t} t⇓λ s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  = _ , _ , e-app-blame-arg {t = t} t⇓λ s⇓v (gg-v⇒v'-2 ⊑v ⊑arg v'⇒b .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-blame-pc t'⇓λ s'⇓v v'⇒v₁ pc'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-app-l {t = t} t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-app-r {t = t} t⇓λ s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑arg v'⇒v₁
... | inj₂ (_ , v⇒b) = _ , _ , e-app-blame-arg {t = t} t⇓λ s⇓v v⇒b
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  = _ , _ , e-app-blame-pc {t = t} t⇓λ s⇓v v⇒v₁ (gg-cast-coe-2 (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) ⊑c pc'⇒b .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-eval-lam t'⇓λ s'⇓v v'⇒v₁ pc'⇒ body'[v₁]⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-app-l {t = t} t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-app-r {t = t} t⇓λ s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑arg v'⇒v₁
... | inj₂ (_ , v⇒b) = _ , _ , e-app-blame-arg {t = t} t⇓λ s⇓v v⇒b
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  with gg-cast-coe-3 (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) ⊑c pc'⇒
... | inj₂ (_ , pc⇒b) = _ , _ , e-app-blame-pc {t = t} t⇓λ s⇓v v⇒v₁ pc⇒b
... | inj₁ (_ , pc⇒ , ⊑pc₁)
  using _ , _ , body[v₁]⇓e ← gg-2 ⊑μ₂ ⊑pc₁ (⊑-subst ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ₂) (⊑-relax ⊆Σ₂ ⊆Σ₂' ⊑body) ⊑v₁) body'[v₁]⇓e
  = _ , _ , e-app-eval-lam {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓e
gg-2 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (e-app-blame-ret t'⇓λ s'⇓v v'⇒v₁ pc'⇒ body'[v₁]⇓v₂ v₂'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-app-l {t = t} t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-app-r {t = t} t⇓λ s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑arg v'⇒v₁
... | inj₂ (_ , v⇒b) = _ , _ , e-app-blame-arg {t = t} t⇓λ s⇓v v⇒b
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  with gg-cast-coe-3 (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) ⊑c pc'⇒
... | inj₂ (_ , pc⇒b) = _ , _ , e-app-blame-pc {t = t} t⇓λ s⇓v v⇒v₁ pc⇒b
... | inj₁ (_ , pc⇒ , ⊑pc₁)
  with gg-3 ⊑μ₂ ⊑pc₁ (⊑-subst ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ₂) (⊑-relax ⊆Σ₂ ⊆Σ₂' ⊑body) ⊑v₁) body'[v₁]⇓v₂
... | inj₂ (_ , _ , body[v₁]⇓e) = _ , _ , e-app-eval-lam {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓e
... | inj₁ (_ , _ , ⊆Σ₃ , ⊆Σ₃' , _ , _ , body[v₁]⇓v₂ , ⊑μ₃ , ⊑v₂)
  = _ , _ , e-app-blame-ret {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓v₂ (gg-v⇒v'-2 ⊑v₂ ⊑ret v₂'⇒b .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-binary ⊑t ⊑s) (e-binary-l t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-binary-l t⇓e
gg-2 ⊑μ ⊑pc (⊑'-binary ⊑t ⊑s) (e-binary-r t'⇓v s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-binary-l t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p₁)
  using _ , _ , s⇓e ← gg-2 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓e
  = _ , _ , e-binary-r t⇓v s⇓e
gg-2 ⊑μ ⊑pc (⊑'-if ⊑t ⊑s₁ ⊑s₂) (e-if t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-if t⇓e
gg-2 ⊑μ ⊑pc (⊑'-if ⊑t ⊑s₁ ⊑s₂) (e-if-true t'⇓v s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-if t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p)
  = _ , _ , e-if-true t⇓v (gg-2 ⊑μ₁ (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s₁) s'⇓e .proj₂ .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-if ⊑t ⊑s₁ ⊑s₂) (e-if-false t'⇓v s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-if t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p)
  = _ , _ , e-if-false t⇓v (gg-2 ⊑μ₁ (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s₂) s'⇓e .proj₂ .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-assign ⊑t ⊑s _ _ _ _) (e-assign-l t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-assign-l t⇓e
gg-2 ⊑μ ⊑pc (⊑'-assign ⊑t ⊑s _ _ _ _) (e-assign-r t'⇓o s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓o
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-assign-l t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓o , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  = _ , _ , e-assign-r t⇓o (gg-2 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓e .proj₂ .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-assign ⊑t ⊑s _ _ _ _) (e-assign-blame t'⇓o s'⇓v v'∈μ v'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓o
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-assign-l t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓o , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-assign-r t⇓o s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  using _ , _ , v∈μ , v'∈μ' , _ ← ⊑ᵘ-apply ⊑μ₂ (⊆Σ₂ o∈Σ) (⊆Σ₂' o∈Σ')
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  = _ , _ , e-assign-blame t⇓o s⇓v v∈μ (gg-v⇒v'-2 ⊑v ⊑in v'⇒b .proj₂)
gg-2 {pc = pc} ⊑μ ⊑pc (⊑'-assign ⊑t ⊑s _ _ _ _) (e-assign-nsu t'⇓o s'⇓v v'∈μ v'⇒v₁ ⋠ℓ)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓o
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-assign-l t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓o , ⊑μ₁ , ⊑ᵛ-value {p = p} (⊑ʳ-ptr {ℓ = ℓ} o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = _ , _ , e-assign-r t⇓o s⇓e
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  using _ , _ , v∈μ , v'∈μ' , _ ← ⊑ᵘ-apply ⊑μ₂ (⊆Σ₂ o∈Σ) (⊆Σ₂' o∈Σ')
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑in v'⇒v₁
... | inj₂ (_ , v⇒b) = _ , _ , e-assign-blame t⇓o s⇓v v∈μ v⇒b
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  = _ , _ , e-assign-nsu t⇓o s⇓v v∈μ v⇒v₁ hole
  where
    hole : ⌊ pc ⌋ ⋎ ⌊ p ⌋ ⋠ ℓ
    hole = ≺-trans ⋠ℓ (join-≼-rev (≼-trans (⊑ᵖ→≼ (⊢⊑ᵖ→⊑ᵖ ⊑pc)) ≼-join-self) (≼-trans (⊑ᵖ→≼ (⊢⊑ᵖ→⊑ᵖ ⊑p)) ≼-join-self-r))
gg-2 ⊑μ ⊑pc (⊑'-ref ⊑t x x₁) (e-ref t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-ref t⇓e
gg-2 ⊑μ ⊑pc (⊑'-ref ⊑t x x₁) (e-ref-nsu t'⇓v ⋠ℓ)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-ref t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ of _ , _ , t⇓v , ⊑μ₁ , ⊑v)
  = _ , _ , e-ref-nsu t⇓v (≺-trans ⋠ℓ (⊑ᵖ→≼ (⊢⊑ᵖ→⊑ᵖ ⊑pc)))
gg-2 ⊑μ ⊑pc (⊑'-deref ⊑t) (e-deref t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-deref t⇓e
gg-2 ⊑μ ⊑pc (⊑'-deref ⊑t) (e-deref-blame t'⇓v v'∈μ v'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-deref t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  using _ , _ , v∈μ , v'∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ₁ o∈Σ o∈Σ'
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  = _ , _ , e-deref-blame t⇓v v∈μ (gg-v⇒v'-2 ⊑v ⊑out v'⇒b .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-cast ⊑t ⊑c) (e-cast t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-cast t⇓e
gg-2 ⊑μ ⊑pc (⊑'-cast ⊑t ⊑c) (e-cast-blame t'⇓v v'⇒b)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-cast t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑v)
  = _ , _ , e-cast-blame t⇓v (gg-v⇒v'-2 ⊑v ⊑c v'⇒b .proj₂)
gg-2 ⊑μ ⊑pc (⊑'-let ⊑t ⊑s) (e-let-l t'⇓e)
  using _ , _ , t⇓e ← gg-2 ⊑μ ⊑pc ⊑t t'⇓e
  = _ , _ , e-let-l t⇓e
gg-2 ⊑μ ⊑pc (⊑'-let ⊑t ⊑s) (e-let-r t'⇓v s'⇓e)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = _ , _ , e-let-l t⇓e
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑v)
  using _ , _ , s⇓e ← gg-2 ⊑μ₁ ⊑pc (⊑-subst ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ₁) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) ⊑v) s'⇓e
  = _ , _ , e-let-r t⇓v s⇓e