open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_; proj₂)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)

open import Label.SecurityLattice

open import Common

module Surface.GradualGuarantee {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import CastCalculus.Syntax
open import Type.Context
open import CastCalculus.Heap
open import CastCalculus.HeapContext
open import Label.Precision
open import Type.Precision
open import Type.ContextPrecision
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.Typing
open import CastCalculus.BigStep
open import CastCalculus.HeapTyping
open import CastCalculus.Preservation
open import GradualGuarantee.Precision
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.HeapPrecision
open import GradualGuarantee.PrecisionTyping
open import GradualGuarantee.GG1
open import GradualGuarantee.GG2
open import GradualGuarantee.GG3
open import Surface.Typing
open import Surface.Precision
open import Surface.CompilePrecision
open import Surface.Compile

private
  variable n : ℕ

surface-static-gradual-guarantee
  : ∀ {Γ Γ' : Context n} {gc gc' t t' T}
  → Γ ⊑ᴳ Γ'
  → gc ⊑ᵍ gc'
  → t ⊑ t'
  → Γ ⨾ gc ⊢ t ⦂ T
  --------------------------------
  → ∃[ T' ] Γ' ⨾ gc' ⊢ t' ⦂ T' × T ⊑ᵀ T'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' ⊑-unit st-unit = _ , st-unit , ⊑ᵀ-Type ⊑ᴿ-Unit ⊑ᵍ-l
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' ⊑-bool st-bool = _ , st-bool , ⊑ᵀ-Type ⊑ᴿ-Bool ⊑ᵍ-l
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-lam g⊑g' S⊑S' t⊑t') (st-lam ⊢t)
  with surface-static-gradual-guarantee (⊑ᴳ-extend Γ⊑Γ' S⊑S') g⊑g' t⊑t' ⊢t
... | _ , ⊢t' , T⊑T'
  = _ , st-lam ⊢t' , ⊑ᵀ-Type (⊑ᴿ-[]→ S⊑S' g⊑g' T⊑T') ⊑ᵍ-l
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' ⊑-var (st-var x∈Γ)
  with ⊑ᴳ-apply Γ⊑Γ' x∈Γ
... | _ , x∈Γ' , T⊑T'
  = _ , st-var x∈Γ' , T⊑T'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-app t⊑t' s⊑s') (st-app ⊢t ⊢s S≾ g≾ gc≾)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t | surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' s⊑s' ⊢s
... | _ , ⊢t' , ⊑ᵀ-Type (⊑ᴿ-[]→ S⊑S' gc₁⊑gc₁' T⊑T') g⊑g' | _ , ⊢s' , S₁⊑S₁'
  = _ , st-app ⊢t' ⊢s' (⊑ᵀ-≾ S≾ S₁⊑S₁' S⊑S') (⊑ᵍ-≾ g≾ g⊑g' gc₁⊑gc₁') (⊑ᵍ-≾ gc≾ gc⊑gc' gc₁⊑gc₁') , joinTG-⊑ T⊑T' g⊑g'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-binary t⊑t' s⊑s') (st-binary ⊢t ⊢s)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t | surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' s⊑s' ⊢s
... | _ , ⊢t' , ⊑ᵀ-Type ⊑ᴿ-Bool g₁⊑g₁' | _ , ⊢s' , ⊑ᵀ-Type ⊑ᴿ-Bool g₂⊑g₂'
  = _ , st-binary ⊢t' ⊢s' , ⊑ᵀ-Type ⊑ᴿ-Bool (⊑ᵍ-̃⋎ g₁⊑g₁' g₂⊑g₂')
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-if t⊑t' s₁⊑s₁' s₂⊑s₂') (st-if ⊢t ⊢s₁ ⊢s₂ S₁⋎S₂)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , ⊑ᵀ-Type ⊑ᴿ-Bool g⊑g'
  with surface-static-gradual-guarantee Γ⊑Γ' (⊑ᵍ-̃⋎ gc⊑gc' g⊑g') s₁⊑s₁' ⊢s₁ | surface-static-gradual-guarantee Γ⊑Γ' (⊑ᵍ-̃⋎ gc⊑gc' g⊑g') s₂⊑s₂' ⊢s₂
... | _ , ⊢s₁' , S₁⊑S₁' | _ , ⊢s₂' , S₂⊑S₂'
  with ⊑-⋎ᵀ S₁⋎S₂ S₁⊑S₁' S₂⊑S₂'
... | _ , S₁'⋎S₂' , S⊑S'
  = _ , st-if ⊢t' ⊢s₁' ⊢s₂' S₁'⋎S₂' , joinTG-⊑ S⊑S' g⊑g'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-ref t⊑t') (st-ref ⊢t g≾ℓ gc≾ℓ)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , ⊑ᵀ-Type R⊑R' g⊑g'
  = _ , st-ref ⊢t' (⊑ᵍ-≾ g≾ℓ g⊑g' ⊑ᵍ-l) (⊑ᵍ-≾ gc≾ℓ gc⊑gc' ⊑ᵍ-l) , ⊑ᵀ-Type (⊑ᴿ-Ref (⊑ᵀ-Type R⊑R' ⊑ᵍ-l)) ⊑ᵍ-l
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-deref t⊑t') (st-deref ⊢t)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , ⊑ᵀ-Type (⊑ᴿ-Ref T⊑T') g⊑g'
  = _ , st-deref ⊢t' , joinTG-⊑ T⊑T' g⊑g'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-assign t⊑t' s⊑s') (st-assign ⊢t ⊢s (≾ᵀ-Type R≾ g'≾) gc≾ g≾)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , ⊑ᵀ-Type (⊑ᴿ-Ref (⊑ᵀ-Type R⊑R' g⊑g')) g₁⊑g₁'
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' s⊑s' ⊢s
... | _ , ⊢s' , ⊑ᵀ-Type R₁⊑R₁' g₂⊑g₂'
  = _ , st-assign ⊢t' ⊢s' (≾ᵀ-Type (⊑ᴿ-≾ R≾ R₁⊑R₁' R⊑R') (⊑ᵍ-≾ g'≾ g₂⊑g₂' g⊑g')) (⊑ᵍ-≾ gc≾ g₁⊑g₁' g⊑g') (⊑ᵍ-≾ g≾ gc⊑gc' g⊑g') , ⊑ᵀ-Type ⊑ᴿ-Unit ⊑ᵍ-l
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-anno t⊑t' S⊑S') (st-anno ⊢t T≾S)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , T⊑T'
  = _ , st-anno ⊢t' (⊑ᵀ-≾ T≾S T⊑T' S⊑S') , S⊑S'
surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' (⊑-let t⊑t' s⊑s') (st-let ⊢t ⊢s)
  with surface-static-gradual-guarantee Γ⊑Γ' gc⊑gc' t⊑t' ⊢t
... | _ , ⊢t' , T⊑T'
  with surface-static-gradual-guarantee (⊑ᴳ-extend Γ⊑Γ' T⊑T') gc⊑gc' s⊑s' ⊢s
... | _ , ⊢s' , S⊑S'
  = _ , st-let ⊢t' ⊢s' , S⊑S'

surface-dynamic-gradual-guarantee
  : ∀ {gc gc' t t' ct ct' T T' pc pc'}
  → t ⊑ t'
  → ⊢ pc ⊑ᵖ pc' ⦂ gc ⊑ᵍ gc'
  → ∅ ⨾ gc ⊢ t ⦂ T ↝ ct
  → ∅ ⨾ gc' ⊢ t' ⦂ T' ↝ ct'
  → (∀ {μ v}
     → ct ∣ μ-∅ ∣ pc ⇓ v ∣ μ
     ----------------------------------------
     → ∃[ Σ ] ∃[ Σ' ] ∃[ v' ] ∃[ μ' ]
           (ct' ∣ μ-∅ ∣ pc' ⇓ v' ∣ μ')
         × (Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ')
         × (∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
  × (∀ {err' μ}
     → ct' ∣ μ-∅ ∣ pc' ⇓error err' ∣ μ
     ---------------------------------------
     → ∃[ err ] ∃[ μ' ] ct ∣ μ-∅ ∣ pc ⇓error err ∣ μ')
  × (∀ {v' μ₁'}
     → ct' ∣ μ-∅ ∣ pc' ⇓ v' ∣ μ₁'
     ------------------------------------------
     → (∃[ Σ₁ ] ∃[ Σ₁' ] ∃[ v ] ∃[ μ₁ ]
          (ct ∣ μ-∅ ∣ pc ⇓ v ∣ μ₁)
        × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
        × (∅ ⨾ ∅ ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'))
     ⊎ (∃[ err ] ∃[ μ₁ ] ct ∣ μ-∅ ∣ pc ⇓error err ∣ μ₁))
surface-dynamic-gradual-guarantee t⊑t' ⊢pc⊑pc' t↝ct t'↝ct'
  with cpp ∅⊑∅ (⊢⊑ᵖ→⊑ᵍ ⊢pc⊑pc') t⊑t' t↝ct t'↝ct'
... | ct⊑ct'
  = (λ ct⇓v → case gg-1 ⊑ᵘ∅ ⊢pc⊑pc' ct⊑ct' ct⇓v of λ {
      (_ , _ , _ , _ , _ , _ , ct'⇓v' , ⊢μ⊑μ' , v⊑v') →
        _ , _ , _ , _ , ct'⇓v' , ⊢μ⊑μ' , v⊑v'
    })
  , (λ ct'⇓err' →
      let _ , _ , ct⇓err = gg-2 ⊑ᵘ∅ ⊢pc⊑pc' ct⊑ct' ct'⇓err'
      in _ , _ , ct⇓err)
  , (λ ct'⇓v' → case gg-3 ⊑ᵘ∅ ⊢pc⊑pc' ct⊑ct' ct'⇓v' of λ {
      (inj₁ (_ , _ , _ , _ , _ , _ , ct⇓v , ⊢μ⊑μ' , v⊑v')) →
        inj₁ (_ , _ , _ , _ , ct⇓v , ⊢μ⊑μ' , v⊑v') ;
      (inj₂ (_ , _ , ct⇓err)) →
        inj₂ (_ , _ , ct⇓err)
    })
