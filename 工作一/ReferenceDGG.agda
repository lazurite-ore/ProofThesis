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

module ReferenceDGG where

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


dgg-legal-func
  : ∀ {Σ Σ' v v' P P' P₁ P₂ T T' T₁ T₂ S S' S₁ S₂ S₁' S₂'}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → LegalFunc v P P₁ P₂
  → S ▹ (S₁ ⇨ S₂)
  → S' ▹ (S₁' ⇨ S₂')
  → T ▹ T₁ ⇨ T₂
  → ⊢ᴾ P₁ ⦂ ⟨ S₁ ⇒ T₁ ⟩
  → ⊢ᴾ P₂ ⦂ ⟨ T₂ ⇒ S₂ ⟩
  → ∃[ P₁' ] ∃[ P₂' ] ∃[ T₁' ] ∃[ T₂' ]
       LegalFunc v' P' P₁' P₂'
     × T' ▹ T₁' ⇨ T₂'
     × ⊢ P₁ ⊑ᴾ P₁' ⦂ ⟨ S₁ ⇒ T₁ ⟩ ⊑ ⟨ S₁' ⇒ T₁' ⟩
     × ⊢ P₂ ⊑ᴾ P₂' ⦂ ⟨ T₂ ⇒ S₂ ⟩ ⊑ ⟨ T₂' ⇒ S₂' ⟩
dgg-legal-func (⊢⊑lam ⊑v x) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖctor {_} {_ ∷ _ ∷ []} (⊢⊑ᵖvec-ctv ⊑P₃ (⊢⊑ᵖvec-cov ⊑P₄ ⊢⊑ᵖvec-nil))) legalFunc ▹⇨ ▹⇨ ▹⇨ ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalFunc , ▹⇨ , (⊢P₁ , ⊢Pc (⊑r→⊢r ⊑P₃ .proj₂ .proj₁) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊑P₃ , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊑p→⊢p ⊑P₄ .proj₂ .proj₁) ≼₄ , ⊑P₂ , ⊑P₄)
dgg-legal-func (⊢⊑lam x₅ x₆) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ ≼-⊤ , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ () x₁₂) legalFunc？
dgg-legal-func (⊢⊑lam x₅ x₆) (⊢Pc _ _ _ , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) x₁₂) legalFunc？ ▹⇨⋆ ▹⇨⋆ ▹⇨ ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalFunc？ , ▹⇨ , (⊢P₁ , ⊢Pc (⊢? _) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊢⊑ʳ？ ≼₅ (⊢? _) , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊢? _) ≼₄ , ⊑P₂ , ⊢⊑ᵖ？ ≼₆ (⊢? _))
dgg-legal-func (⊢⊑lam x₅ x₆) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) ()) legalFunc？ ▹⇨ ▹⇨⋆ ▹⇨ ⊢P₁ ⊢P₂
dgg-legal-func (⊢⊑lam ⊑v x) (⊢Pc _ _ _ , ⊢Pc _ _ _ , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv _ (⊢⊑ʳvec-cov _ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons _ (cons _ nil))) ()) legalFunc ▹⇨⋆ ▹⇨⋆ ▹⇨ ⊢P₁ ⊢P₂
dgg-legal-func (⊢⊑lam ⊑v x) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) x₂) legalFunc ▹⇨ ▹⇨⋆ ▹⇨ ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalFunc？ , ▹⇨ , (⊢P₁ , ⊢Pc (⊢? _) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊢⊑ʳ？ ≼₅ (⊢P→⊢p ⊢P₁ .proj₁) , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊢? _) ≼₄ , ⊑P₂ , ⊢⊑ᵖ？ ≼₆ (⊢P→⊢p ⊢P₂ .proj₂))

dgg-legal-ref
  : ∀ {Σ Σ' v v' P P' P₁ P₂ T T' T₁ T₂ S S' S₁ S₂ S₁' S₂'}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → LegalRef v P P₁ P₂
  → S ▹ (TRef⟨ S₁ ∥ S₂ ⟩)
  → S' ▹ (TRef⟨ S₁' ∥ S₂' ⟩)
  → T ▹ TRef⟨ T₁ ∥ T₂ ⟩
  → ⊢ᴾ P₁ ⦂ ⟨ S₁ ⇒ T₁ ⟩
  → ⊢ᴾ P₂ ⦂ ⟨ T₂ ⇒ S₂ ⟩
  → ∃[ P₁' ] ∃[ P₂' ] ∃[ T₁' ] ∃[ T₂' ]
       LegalRef v' P' P₁' P₂'
     × T' ▹ TRef⟨ T₁' ∥ T₂' ⟩
     × ⊢ P₁ ⊑ᴾ P₁' ⦂ ⟨ S₁ ⇒ T₁ ⟩ ⊑ ⟨ S₁' ⇒ T₁' ⟩
     × ⊢ P₂ ⊑ᴾ P₂' ⦂ ⟨ T₂ ⇒ S₂ ⟩ ⊑ ⟨ T₂' ⇒ S₂' ⟩
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖctor {_} {_ ∷ _ ∷ []} (⊢⊑ᵖvec-ctv ⊑P₃ (⊢⊑ᵖvec-cov ⊑P₄ ⊢⊑ᵖvec-nil))) legalRef ▹Ref ▹Ref ▹Ref ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalRef , ▹Ref , (⊢P₁ , ⊢Pc (⊑r→⊢r ⊑P₃ .proj₂ .proj₁) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊑P₃ , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊑p→⊢p ⊑P₄ .proj₂ .proj₁) ≼₄ , ⊑P₂ , ⊑P₄)
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ ≼-⊤ , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ () x₁₂) legalRef？
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ _ , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) x₁₂) legalRef？ ▹Ref⋆ ▹Ref⋆ ▹Ref ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalRef？ , ▹Ref , (⊢P₁ , ⊢Pc (⊢? _) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊢⊑ʳ？ ≼₅ (⊢? _) , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊢? _) ≼₄ , ⊑P₂ , ⊢⊑ᵖ？ ≼₆ (⊢? _))
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) ()) legalRef？ ▹Ref ▹Ref⋆ ▹Ref ⊢P₁ ⊢P₂
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ _ , ⊢Pc _ _ _ , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv _ (⊢⊑ʳvec-cov _ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons _ (cons _ nil))) ()) legalRef ▹Ref⋆ ▹Ref⋆ ▹Ref ⊢P₁ ⊢P₂
dgg-legal-ref (⊢⊑ptr _ _) (⊢Pc _ _ (≼-ctor (cons ≼₁ (cons ≼₂ nil))) , ⊢Pc _ _ (≼-ctor (cons ≼₃ (cons ≼₄ nil))) , ⊢⊑ʳctor {_} {_ ∷ _ ∷ []} (⊢⊑ʳvec-ctv ⊑P₁ (⊢⊑ʳvec-cov ⊑P₂ ⊢⊑ʳvec-nil)) , ⊢⊑ᵖ？ (≼-ctor (cons ≼₅ (cons ≼₆ nil))) x₂) legalRef ▹Ref ▹Ref⋆ ▹Ref ⊢P₁ ⊢P₂
  = _ , _ , _ , _ , legalRef？ , ▹Ref , (⊢P₁ , ⊢Pc (⊢? _) (⊑p→⊢p ⊑P₁ .proj₂ .proj₁) ≼₃ , ⊢⊑ʳ？ ≼₅ (⊢P→⊢p ⊢P₁ .proj₁) , ⊑P₁) , (⊢P₂ , ⊢Pc (⊑r→⊢r ⊑P₂ .proj₂ .proj₁) (⊢? _) ≼₄ , ⊑P₂ , ⊢⊑ᵖ？ ≼₆ (⊢P→⊢p ⊢P₂ .proj₂))


dgg-cast
  : ∀ {P P' Σ Σ' T S T' S' v val v' val' v₁ val₁}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → cast-value P v val ≡ just (v₁ , val₁)
  → ∃[ v₁' ] ∃[ val₁' ]
      cast-value P' v' val' ≡ just (v₁' , val₁')
    × ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v₁ ⊑ v₁' ⦂ S ⊑ S'
dgg-cast {val = v-base x} {val' = v-base _} ⊢⊑int ⊑P refl = _ , _ , refl , ⊢⊑cast ⊢⊑int ⊑P
dgg-cast {val = v-base x} {val' = v-base _} ⊢⊑float ⊑P refl = _ , _ , refl , ⊢⊑cast ⊢⊑float ⊑P
dgg-cast {val = v-base x} {val' = v-base _} ⊢⊑unit ⊑P refl = _ , _ , refl , ⊢⊑cast ⊢⊑unit ⊑P
dgg-cast {val = v-base x} {val' = v-base _} (⊢⊑ptr x₁ x₂) ⊑P refl = _ , _ , refl , ⊢⊑cast (⊢⊑ptr x₁ x₂) ⊑P
dgg-cast {val = v-base x} {val' = v-base _} (⊢⊑lam ⊑v x₁) ⊑P refl = _ , _ , refl , ⊢⊑cast (⊢⊑lam ⊑v x₁) ⊑P
dgg-cast {val = v-cast x p} {val' = v-cast _ _} (⊢⊑cast ⊑v ⊑P₁) ⊑P₂ cv
  with cast-succ→mg-succ cv
... | _ , mg
  with merge-precision-1 ⊑P₁ ⊑P₂ mg
... | _ , mg' , ⊑P
  rewrite mg' | cast-is-cast mg cv
  = _ , _ , refl , ⊢⊑cast ⊑v ⊑P

-- data IsError : ∀ {n} → Term n → Set where
--   isError : IsError error

dgg
  : ∀ {Σ Σ' T T' t t' t₁ μ μ' μ₁ }
  → μ ∣ t ⟶ μ₁ ∣ t₁
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  --------------------------------------------------
  → ∃[ Σ₁ ] ∃[ Σ₁' ]
      Σ ⊆ Σ₁ × Σ' ⊆ Σ₁' ×
    ∃[ t₁' ] ∃[ μ₁' ]
        (μ' ∣ t' ⟶ μ₁' ∣ t₁')
      × (Σ₁ ⨾ Σ₁' ⊢ μ₁ ⊑ᵘ μ₁')
      × (∅ ∣ ∅ ⨾ Σ₁ ∣ Σ₁' ⊢ t₁ ⊑ t₁' ⦂ T ⊑ T')
dgg (step-β x) ⊑μ (⊢⊑app (⊢⊑lam ⊑t x₃) ⊑s ▹⇨ ▹⇨)
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-β (⊑v→is-value x ⊑s) , ⊑μ , ⊑-subst ⊑ᴳ∅ (⊑μ→⊑Σ  ⊑μ) ⊑t ⊑s
dgg (step-β-cast x legal-func) ⊑μ (⊢⊑app (⊢⊑cast ⊑t ⊑P) ⊑s ▹₁ ▹₂)
  using _ , _ , ▹₃ , ⊢P₁ , ⊢P₂ ← legal-func-lemma legal-func (⊑P→⊢P ⊑P .proj₁) ▹₁
  using _ , _ , _ , _ , legal-func' , ▹₄ , ⊑P₁ , ⊑P₂  ← dgg-legal-func ⊑t ⊑P legal-func ▹₁ ▹₂ ▹₃ ⊢P₁ ⊢P₂
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-β-cast (⊑v→is-value x ⊑s) legal-func' , ⊑μ , ⊢⊑cast (⊢⊑app ⊑t (⊢⊑cast ⊑s ⊑P₁) ▹₃ ▹₄) ⊑P₂
dgg {Σ} {Σ'} {μ = μ} {μ'} (step-ref val) ⊑μ (⊢⊑ref {T = T} {T'} ⊑t)
  = _ , _ , ⊆-new (⊑μ→⊢μ ⊑μ .proj₁) , ⊆-new (⊑μ→⊢μ ⊑μ .proj₂) , _ , _ , step-ref (⊑v→is-value val ⊑t) , ⊑ᵘnew ⊑μ ⊑t val (⊑v→is-value val ⊑t) , hole
  where
    hole : ∅ ∣ ∅ ⨾ Σ [ ∥ μ ∥ ⦂ T ] ∣ Σ' [ ∥ μ' ∥ ⦂ T' ] ⊢ tm-ptr ∥ μ ∥ ⊑ tm-ptr ∥ μ' ∥ ⦂ TRef⟨ T ∥ T ⟩ ⊑ TRef⟨ T' ∥ T' ⟩
    hole rewrite ⊑μ→len≡ ⊑μ = ⊢⊑ptr Hereˢ Hereˢ
dgg (step-deref v∈μ) ⊑μ (⊢⊑deref (⊢⊑ptr o∈Σ o∈Σ') ▹Ref ▹Ref)
  using _ , _ , _ , _ , v'∈μ , v∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  with ∈μ-det v∈μ v'∈μ
... | refl
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-deref v∈μ' , ⊑μ , ⊑v
dgg (step-deref-cast legal-ref) ⊑μ (⊢⊑deref (⊢⊑cast ⊑t ⊑P) ▹₁ ▹₂)
  using _ , _ , ▹₃ , ⊢P₁ , ⊢P₂ ← legal-ref-lemma legal-ref (⊑P→⊢P ⊑P .proj₁) ▹₁
  using _ , _ , _ , _ , legal-ref' , ▹₄ , ⊑P₁ , ⊑P₂  ← dgg-legal-ref ⊑t ⊑P legal-ref ▹₁ ▹₂ ▹₃ ⊢P₁ ⊢P₂
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-deref-cast legal-ref' , ⊑μ , ⊢⊑cast (⊢⊑deref ⊑t ▹₃ ▹₄) ⊑P₂
dgg (step-assign val v∈μ) ⊑μ (⊢⊑assign (⊢⊑ptr o∈Σ o∈Σ') ⊑s ▹Ref ▹Ref)
  using _ , _ , _ , _ , v'∈μ , v∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-assign (⊑v→is-value val ⊑s) v∈μ' , ⊑ᵘupdate ⊑μ ⊑s o∈Σ o∈Σ' v'∈μ v∈μ' val (⊑v→is-value val ⊑s) , ⊢⊑unit
dgg (step-assign-cast val legal-ref) ⊑μ (⊢⊑assign (⊢⊑cast ⊑t ⊑P) ⊑s ▹₁ ▹₂)
  using _ , _ , ▹₃ , ⊢P₁ , ⊢P₂ ← legal-ref-lemma legal-ref (⊑P→⊢P ⊑P .proj₁) ▹₁
  using _ , _ , _ , _ , legal-ref' , ▹₄ , ⊑P₁ , ⊑P₂  ← dgg-legal-ref ⊑t ⊑P legal-ref ▹₁ ▹₂ ▹₃ ⊢P₁ ⊢P₂
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ ,  step-assign-cast (⊑v→is-value val ⊑s) legal-ref' , ⊑μ , ⊢⊑assign ⊑t (⊢⊑cast ⊑s ⊑P₁) ▹₃ ▹₄
dgg (step-cast val cast) ⊑μ (⊢⊑cast ⊑t ⊑P)
  using _ , _ , cast' , ⊑v ← dgg-cast {val = val} {val' = ⊑v→is-value val ⊑t} ⊑t ⊑P cast
  = _ , _ , ⊆-refl , ⊆-refl , _ , _ , step-cast (⊑v→is-value val ⊑t) cast' , ⊑μ , ⊑v
dgg (step-ctx {E} t⟶t₁) ⊑μ ⊑plug
  with ⊑-is-plug {E} ⊑plug
... | E' , _ , refl , ⊑E
  using _ , _ , ⊑t , f ← ⊑-plug-any ⊑E ⊑plug
  using _ , _ , ⊆₁ , ⊆₁' , _ , _ , t'⟶t₁' , ⊑μ' , ⊑t₁ ← dgg t⟶t₁ ⊑μ ⊑t
  = _ , _ , ⊆₁ , ⊆₁' , _ , _ , step-ctx {E'} t'⟶t₁' , ⊑μ' , f ⊆₁ ⊆₁' ⊑t₁
-- dgg step-ctx-err ⊑μ ⊑t = {!   !}
-- dgg (step-cast-err val x) ⊑μ (⊢⊑cast (⊢⊑cast ⊑t ⊑P') ⊑P)
--   with progress (⊑μ→⊢μ ⊑μ .proj₂) (⊑t→⊢t ⊑ᴳ∅ (⊑μ→⊑Σ ⊑μ) (⊢⊑cast (⊢⊑cast ⊑t ⊑P') ⊑P) .proj₂ .proj₁)
-- ... | done (v-cast () _)
-- ... | step t⟶t₁ = {! preservation t⟶t₁  !}
-- -- = _ , _ , ⊆-refl , ⊆-refl , _ , _ , {!    !} , ⊑μ , {! ⊑t→⊢t ⊑ᴳ∅ (⊑μ→⊑Σ ⊑μ) ⊑t .proj₂ .proj₁   !}
-- dgg (step-β-cast-err x x₁ x₂) ⊑μ ⊑t = {!   !}
-- dgg (step-deref-err x x₁) ⊑μ ⊑t = {!   !}
-- dgg (step-assign-cast-err x x₁ x₂) ⊑μ ⊑t = {!   !}