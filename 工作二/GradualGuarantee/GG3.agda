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

-- import Data.Vec.Base

open import Label.SecurityLattice


open import Common

module GradualGuarantee.GG3 {{ 𝓛 : Lattice }} where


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

private
  variable n : ℕ

gg-3
  : ∀ {Σ Σ' gc gc'} {t t' : Term 0} {T T' μ μ' v' μ₁' pc pc'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ⊢ pc ⊑ᵖ pc' ⦂ gc ⊑ᵍ gc'
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  → t' ∣ μ' ∣ pc' ⇓ v' ∣ μ₁'
  ----------------------------------------------------
  → (∃[ Σ₁ ] ∃[ Σ₁' ]
       Σ ⊆ Σ₁ × Σ' ⊆ Σ₁' ×
     ∃[ v ] ∃[ μ₁ ]
         (t ∣ μ ∣ pc ⇓ v ∣ μ₁)
       × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
       × (∅ ⨾ ∅ ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
  ⊎ (∃[ err ] ∃[ μ₁ ] t ∣ μ ∣ pc ⇓error err ∣ μ₁)
gg-3 ⊑μ ⊑pc (⊑'-val ⊑v) b-val
  = inj₁ (_ , _ , ⊆-refl , ⊆-refl , _ , _ , b-val , ⊑μ , ⊑v)
gg-3 ⊑μ ⊑pc (⊑'-app {t = t} ⊑t ⊑s) (b-app t'⇓λ s'⇓v v'⇒v₁ pc'⇒ body'[v₁]⇓v₂ v₂'⇒v₃)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓λ
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-app-l {t = t} t⇓e)
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓λ , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-lam ⊑c ⊑body ⊑arg ⊑ret) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-app-r {t = t} t⇓λ s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑arg v'⇒v₁
... | inj₂ (_ , v⇒b) = inj₂ (_ , _ , e-app-blame-arg {t = t} t⇓λ s⇓v v⇒b)
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  with gg-cast-coe-3 (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) ⊑c pc'⇒
... | inj₂ (_ , pc⇒b) = inj₂ (_ , _ , e-app-blame-pc {t = t} t⇓λ s⇓v v⇒v₁ pc⇒b)
... | inj₁ (_ , pc⇒ , ⊑pc₁)
  with gg-3 ⊑μ₂ ⊑pc₁ (⊑-subst ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ₂) (⊑-relax ⊆Σ₂ ⊆Σ₂' ⊑body) ⊑v₁) body'[v₁]⇓v₂
... | inj₂ (_ , _ , body[v₁]⇓e) = inj₂ (_ , _ , e-app-eval-lam {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓e)
... | inj₁ (_ , _ , ⊆Σ₃ , ⊆Σ₃' , _ , _ , body[v₁]⇓v₂ , ⊑μ₃ , ⊑v₂)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₃) ⊑v₂ ⊑ret v₂'⇒v₃
... | inj₂ (_ , v₂⇒b) = inj₂ (_ , _ , e-app-blame-ret {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓v₂ v₂⇒b)
... | inj₁ (_ , v₂⇒v₃ , ⊑v₃)
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ (⊆-trans ⊆Σ₂ ⊆Σ₃) , ⊆-trans ⊆Σ₁' (⊆-trans ⊆Σ₂' ⊆Σ₃')
    , _ , _ , b-app {t = t} t⇓λ s⇓v v⇒v₁ pc⇒ body[v₁]⇓v₂ v₂⇒v₃ , ⊑μ₃
    , ⊑-joinVP ⊑v₃ ⊑p)
gg-3 ⊑μ ⊑pc (⊑'-binary {t = t} ⊑t ⊑s) (b-binary t'⇓v s'⇓v)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-binary-l {t = t} t⇓e)
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓v , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p₁)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-binary-r {t = t} t⇓v s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑ᵛ-value ⊑ʳ-bool ⊑p₂)
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ ⊆Σ₂ , ⊆-trans ⊆Σ₁' ⊆Σ₂' , _ , _
    , b-binary t⇓v s⇓v , ⊑μ₂ , ⊑ᵛ-value ⊑ʳ-bool (⊢⊔⊑ᵖ⊔ ⊑p₁ ⊑p₂))
gg-3 ⊑μ ⊑pc (⊑'-if {t = t} ⊑t ⊑s₁ ⊑s₂) (b-if-true t'⇓b s'⇓v)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓b
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-if {t = t} t⇓e)
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓b , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p)
  with gg-3 ⊑μ₁ (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s₁) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-if-true {t = t} t⇓b s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ ⊆Σ₂ , ⊆-trans ⊆Σ₁' ⊆Σ₂' , _ , _
    , b-if-true t⇓b s⇓v , ⊑μ₂ , ⊑-joinVP ⊑v ⊑p)
gg-3 ⊑μ ⊑pc (⊑'-if {t = t} ⊑t ⊑s₁ ⊑s₂) (b-if-false t'⇓b s'⇓v)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓b
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-if {t = t} t⇓e)
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓b , ⊑μ₁ , ⊑ᵛ-value ⊑ʳ-bool ⊑p)
  with gg-3 ⊑μ₁ (⊢⊔⊑ᵖ⊔ ⊑pc ⊑p) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s₂) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-if-false {t = t} t⇓b s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ ⊆Σ₂ , ⊆-trans ⊆Σ₁' ⊆Σ₂' , _ , _
    , b-if-false t⇓b s⇓v , ⊑μ₂ , ⊑-joinVP ⊑v ⊑p)
gg-3 {pc = pc} ⊑μ ⊑pc (⊑'-assign {t = t} ⊑t ⊑s _ _ _ _) (b-assign t'⇓o s'⇓v v'∈μ v'⇒v₁ ≼ℓ)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓o
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-assign-l {t = t} t⇓e)
... | inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , t⇓o , ⊑μ₁ , ⊑ᵛ-value {p = p} (⊑ʳ-ptr {ℓ = ℓ} o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  with gg-3 ⊑μ₁ ⊑pc (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-assign-r {t = t} t⇓o s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v)
  using _ , _ , v∈μ , v'∈μ' , _ ← ⊑ᵘ-apply ⊑μ₂ (⊆Σ₂ o∈Σ) (⊆Σ₂' o∈Σ')
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₂) ⊑v ⊑in v'⇒v₁
... | inj₂ (_ , v⇒b) = inj₂ (_ , _ , e-assign-blame {t = t} t⇓o s⇓v v∈μ v⇒b)
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  with ≼-dec (⌊ pc ⌋ ⋎ ⌊ p ⌋) ℓ
... | no ⋠₁ = inj₂ (_ , _ , e-assign-nsu {t = t} t⇓o s⇓v v∈μ v⇒v₁ ⋠₁)
... | yes ≼₁
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ ⊆Σ₂ , ⊆-trans ⊆Σ₁' ⊆Σ₂' , _ , _
    , b-assign t⇓o s⇓v v∈μ v⇒v₁ ≼₁
    , ⊑ᵘupdate ⊑μ₂ ⊑v₁ (⊆Σ₂ o∈Σ) (⊆Σ₂' o∈Σ') v∈μ v'∈μ
    , ⊑ᵛ-value ⊑ʳ-unit (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁))
gg-3 {pc = pc} ⊑μ ⊑pc (⊑'-ref {ℓ = ℓ} {R = R} {R' = R'} {P = P} {P' = P'} ⊑t _ _) (b-ref {μ₁ = μ₁'} t'⇓v pc'≼ℓ)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-ref t⇓e)
... | inj₁ (Σ₁ , Σ₁' , ⊆Σ₁ , ⊆Σ₁' , _ of _ , μ₁ , t⇓v , ⊑μ₁ , ⊑v)
  with ≼-dec ⌊ pc ⌋ ℓ
... | no ⋠₁ = inj₂ (_ , _ , e-ref-nsu t⇓v ⋠₁)
... | yes ≼₁
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ₁
  using _ , _ , ⊑T ← ⊑t→⊢t ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ) ⊑t
  = inj₁ (_ , _ , ⊆-trans ⊆Σ₁ (⊆-new ⊢μ) , ⊆-trans ⊆Σ₁' (⊆-new ⊢μ') , _ , _
  , b-ref t⇓v ≼₁ , ⊑ᵘnew ⊑μ₁ ⊑v
  , ⊑ᵛ-value hole (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁))
  where
    hole :
      let c = to-coe-1 (R ofᵀ l ℓ) P in
      let c' = to-coe-1 (R' ofᵀ l ℓ) P' in
      ∅ ⨾ ∅ ∣ Σ₁ [ ∥ μ₁ ∥ ⦂ R ofᵀ l ℓ ] ⨾ Σ₁' [ ∥ μ₁' ∥ ⦂ R' ofᵀ l ℓ ] ⊢
        r-ptr ∥ μ₁ ∥ ℓ c c ⊑ʳ r-ptr ∥ μ₁' ∥ ℓ c' c' ⦂
          Ref (R ofᵀ l ℓ) ⊑ Ref (R' ofᵀ l ℓ)
    hole rewrite ⊑μ→len≡ ⊑μ₁ = ⊑ʳ-ptr Hereˢ Hereˢ (⊑-to-coe-1 ⊑T) (⊑-to-coe-1 ⊑T)
gg-3 ⊑μ ⊑pc (⊑'-deref {t = t} ⊑t) (b-deref t'⇓o v∈μ' v'⇒v₁)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓o
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-deref t⇓e)
... | inj₁ (Σ₁ , Σ₁' , ⊆Σ₁ , ⊆Σ₁' , (_ of _) , μ₁ , t⇓o , ⊑μ₁ , ⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) ⊑p)
  using _ , _ , v∈μ , v'∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ₁ o∈Σ o∈Σ'
  with ∈μ-det v∈μ' v'∈μ'
... | refl
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₁) ⊑v ⊑out v'⇒v₁
... | inj₂ (_ , v⇒b) = inj₂ (_ , _ , e-deref-blame {t = t} t⇓o v∈μ v⇒b)
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  = inj₁
    ( _ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , b-deref t⇓o v∈μ v⇒v₁
    , ⊑μ₁ , ⊑-joinVP ⊑v₁ ⊑p)
gg-3 ⊑μ ⊑pc (⊑'-cast ⊑t ⊑c) (b-cast t'⇓v v'⇒v₁)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-cast t⇓e)
... | inj₁ (Σ₁ , Σ₁' , ⊆Σ₁ , ⊆Σ₁' , _ , μ₁ , t⇓v , ⊑μ₁ , ⊑v)
  with gg-v⇒v'-3 (⊑μ→⊑Σ ⊑μ₁) ⊑v ⊑c v'⇒v₁
... | inj₂ (_ , v⇒b) = inj₂ (_ , _ , e-cast-blame t⇓v v⇒b)
... | inj₁ (_ , v⇒v₁ , ⊑v₁)
  = inj₁ (_ , _ , ⊆Σ₁ , ⊆Σ₁' , _ , _ , b-cast t⇓v v⇒v₁ , ⊑μ₁ , ⊑v₁)
gg-3 ⊑μ ⊑pc (⊑'-let ⊑t ⊑s) (b-let t'⇓v s'⇓v)
  with gg-3 ⊑μ ⊑pc ⊑t t'⇓v
... | inj₂ (_ , _ , t⇓e) = inj₂ (_ , _ , e-let-l t⇓e)
... | inj₁ (Σ₁ , Σ₁' , ⊆Σ₁ , ⊆Σ₁' , _ , μ₁ , t⇓v , ⊑μ₁ , ⊑v)
  with gg-3 ⊑μ₁ ⊑pc (⊑-subst ⊑ᴳ-∅ (⊑μ→⊑Σ ⊑μ₁) (⊑-relax ⊆Σ₁ ⊆Σ₁' ⊑s) ⊑v) s'⇓v
... | inj₂ (_ , _ , s⇓e) = inj₂ (_ , _ , e-let-r t⇓v s⇓e)
... | inj₁ (_ , _ , ⊆Σ₂ , ⊆Σ₂' , _ , _ , s⇓v , ⊑μ₂ , ⊑v₁)
  = inj₁
    ( _ , _ , ⊆-trans ⊆Σ₁ ⊆Σ₂ , ⊆-trans ⊆Σ₁' ⊆Σ₂' , _ , _
    , b-let t⇓v s⇓v , ⊑μ₂ , ⊑v₁)
