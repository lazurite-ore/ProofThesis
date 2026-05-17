open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl; ≤-reflexive; <-irrefl; <⇒≢ )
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


module ReferencePrecision where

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

private
  variable n : ℕ

infix 4 _∣_⨾_∣_⊢_⊑_⦂_⊑_

data _∣_⨾_∣_⊢_⊑_⦂_⊑_ : Context n → Context n → HeapContext → HeapContext → Term n → Term n → OpenElement → OpenElement → Set where

  ⊢⊑int
    : ∀ {Γ Γ' : Context n} {Σ Σ' z}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-int z ⊑ tm-int z ⦂ TInt ⊑ TInt
  
  ⊢⊑float
    : ∀ {Γ Γ' : Context n} {Σ Σ' f}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-float f ⊑ tm-float f ⦂ TFloat ⊑ TFloat
  
  ⊢⊑unit
    : ∀ {Γ Γ' : Context n} {Σ Σ'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-unit ⊑ tm-unit ⦂ TUnit ⊑ TUnit
  
  ⊢⊑ptr
    : ∀ {Γ Γ' : Context n} {Σ Σ' o T T'}
    → o ⦂ T ∈ Σ
    → o ⦂ T' ∈ Σ'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-ptr o ⊑ tm-ptr o ⦂ TRef⟨ T ∥ T ⟩ ⊑ TRef⟨ T' ∥ T' ⟩
  
  ⊢⊑var
    : ∀ {Γ Γ' : Context n} {Σ Σ' x T T'}
    → Γ ∋ x ⦂ T
    → Γ' ∋ x ⦂ T'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-var x ⊑ tm-var x ⦂ T ⊑ T'
  
  ⊢⊑lam
    : ∀ {Γ Γ' : Context n} {Σ Σ' T T' t t' S S'}
    → (T ∷ Γ) ∣ (T' ∷ Γ') ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ S ⊑ S'
    → T ⊑ᵒ T'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-lam T t ⊑ tm-lam T' t' ⦂ (T ⇨ S) ⊑ (T' ⇨ S')
  
  ⊢⊑app
    : ∀ {Γ Γ' : Context n} {Σ Σ' t₁ t₁' t₂ t₂' T T' S S' T₁ T₁'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t₁ ⊑ t₁' ⦂ T ⊑ T'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t₂ ⊑ t₂' ⦂ S ⊑ S'
    → T ▹ S ⇨ T₁
    → T' ▹ S' ⇨ T₁'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-app t₁ t₂ ⊑ tm-app t₁' t₂' ⦂ T₁ ⊑ T₁'
  
  ⊢⊑ref
    : ∀ {Γ Γ' : Context n} {Σ Σ' t t' T T'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-ref t ⊑ tm-ref t' ⦂ TRef⟨ T ∥ T ⟩ ⊑ TRef⟨ T' ∥ T' ⟩
  
  ⊢⊑deref
    : ∀ {Γ Γ' : Context n} {Σ Σ' t t' T T' T₁ T₂ T₁' T₂'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
    → T ▹ TRef⟨ T₁ ∥ T₂ ⟩
    → T' ▹ TRef⟨ T₁' ∥ T₂' ⟩
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-deref t ⊑ tm-deref t' ⦂ T₂ ⊑ T₂'
  
  ⊢⊑assign
    : ∀ {Γ Γ' : Context n} {Σ Σ' t₁ t₁' t₂ t₂' T T' T₁ T₂ T₁' T₂'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t₁ ⊑ t₁' ⦂ T ⊑ T'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t₂ ⊑ t₂' ⦂ T₁ ⊑ T₁'
    → T ▹ TRef⟨ T₁ ∥ T₂ ⟩
    → T' ▹ TRef⟨ T₁' ∥ T₂' ⟩
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-assign t₁ t₂ ⊑ tm-assign t₁' t₂' ⦂ TUnit ⊑ TUnit
  
  ⊢⊑cast
    : ∀ {Γ Γ' : Context n} {Σ Σ' t t' P P' T S T' S'}
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
    → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-cast t P ⊑ tm-cast t' P' ⦂ S ⊑ S'
  
  -- ⊢⊑error
  --   : ∀ {Γ Γ' : Context n} {Σ Σ' t' T T'}
  --   → Γ' ⨾ Σ' ⊢ t' ⦂ T'
  --   → T ⊑ᵒ T'
  --   → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ tm-error ⊑ t' ⦂ T ⊑ T'




infix 4 _⊑ᴳ_

data _⊑ᴳ_ : ∀ {n} → Context n → Context n → Set where
  ⊑ᴳ∅ : ∅ ⊑ᴳ ∅
  ⊑ᴳcons
    : ∀ {Γ Γ' : Context n} {T T'}
    → Γ ⊑ᴳ Γ'
    → T ⊑ᵒ T'
    ---------------------
    → Γ ⸴ T ⊑ᴳ Γ' ⸴ T'

⊑ᴳ-apply
  : ∀ {Γ Γ' : Context n}
  → Γ ⊑ᴳ Γ'
  → ∀ {x T}
  → Γ ∋ x ⦂ T
  → ∃[ T' ] Γ' ∋ x ⦂ T' × T ⊑ᵒ T'
⊑ᴳ-apply (⊑ᴳcons Γ⊑Γ' T⊑T') {.fzero} {T} here = _ , here , T⊑T'
⊑ᴳ-apply (⊑ᴳcons Γ⊑Γ' T⊑T') {.(fsuc _)} {T} (there x∈Γ)
  with ⊑ᴳ-apply Γ⊑Γ' x∈Γ
... | _ , x∈Γ' , S⊑S' = _ , there x∈Γ' , S⊑S'

⊑ᴳ-lift
  : ∀ {Γ Γ' : Context n} {T T'} {x}
  → Γ ⊑ᴳ Γ'
  → T ⊑ᵒ T'
  ---------------------------------
  → liftΓ Γ x T ⊑ᴳ liftΓ Γ' x T'
⊑ᴳ-lift {x = fzero} ⊑ᴳ∅ T⊑T' = ⊑ᴳcons ⊑ᴳ∅ T⊑T'
⊑ᴳ-lift {x = fzero} (⊑ᴳcons Γ⊑Γ' S⊑S') T⊑T' = ⊑ᴳcons (⊑ᴳcons Γ⊑Γ' S⊑S') T⊑T'
⊑ᴳ-lift {x = fsuc x} (⊑ᴳcons Γ⊑Γ' S⊑S') T⊑T' = ⊑ᴳcons (⊑ᴳ-lift Γ⊑Γ' T⊑T') S⊑S'


infix 4 _⊑ˢ_

data _⊑ˢ_ : HeapContext → HeapContext → Set where
  ⊑ˢ∅ : Σ-∅ ⊑ˢ Σ-∅
  ⊑ˢcons
    : ∀ {o T T' Σ Σ'}
    → T ⊑ᵒ T'
    → Σ ⊑ˢ Σ'
    ---------------------------------
    → Σ [ o ⦂ T ] ⊑ˢ Σ' [ o ⦂ T' ]

⊑ˢ-forward
   : ∀ {Σ Σ'}
   → Σ ⊑ˢ Σ'
   → ∀ {o T}
   → o ⦂ T ∈ Σ
   ----------------------------------------
   → ∃[ T' ] o ⦂ T' ∈ Σ' × T ⊑ᵒ T'
⊑ˢ-forward (⊑ˢcons x ⊑Σ) Hereˢ = _ , Hereˢ , x
⊑ˢ-forward (⊑ˢcons x ⊑Σ) (Thereˢ x₁ o∈Σ)
  using _ , o∈Σ' , ⊑T ← ⊑ˢ-forward ⊑Σ o∈Σ
  = _ , Thereˢ x₁ o∈Σ' , ⊑T

⊑ˢ-backward
   : ∀ {Σ Σ'}
   → Σ ⊑ˢ Σ'
   → ∀ {o T'}
   → o ⦂ T' ∈ Σ'
   ----------------------------------------
   → ∃[ T ] o ⦂ T ∈ Σ × T ⊑ᵒ T'
⊑ˢ-backward (⊑ˢcons x ⊑Σ) Hereˢ = _ , Hereˢ , x
⊑ˢ-backward (⊑ˢcons x ⊑Σ) (Thereˢ x₁ o∈Σ) 
  using _ , o∈Σ' , ⊑T ← ⊑ˢ-backward ⊑Σ o∈Σ
  = _ , Thereˢ x₁ o∈Σ' , ⊑T


⊑t→⊢t
  : ∀ {Γ Γ' : Context n} {Σ Σ' t t' T T'}
  → Γ ⊑ᴳ Γ'
  → Σ ⊑ˢ Σ'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  ---------------------------------------------------------
  → Γ ⨾ Σ ⊢ t ⦂ T × Γ' ⨾ Σ' ⊢ t' ⦂ T' × T ⊑ᵒ T'
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑int {Γ} {Γ'} {Σ} {Σ'} {z})
  = ⊢int , ⊢int , ⊑ᵒprim
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑float {Γ} {Γ'} {Σ} {Σ'} {f})
  = ⊢float , ⊢float , ⊑ᵒprim
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑unit {Γ} {Γ'} {Σ} {Σ'})
  = ⊢unit , ⊢unit , ⊑ᵒprim
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑ptr {Γ} {Γ'} {Σ} {Σ'} {o} {T} {T'} o∈Σ o∈Σ')
  using _ , T'∈Σ' , ⊑T ← ⊑ˢ-forward Σ⊑Σ' o∈Σ
  rewrite ∈Σ-det o∈Σ' T'∈Σ'
  = ⊢ptr o∈Σ , ⊢ptr T'∈Σ' , ⊑ᵒctor (⊑ᵒcons ⊑T (⊑ᵒcons ⊑T ⊑ᵒnil)) -- ⊑ᵒ-ctor-cov (⊑ᵒcons (⊑ᵒcons ⊑ᵒ-⋆ ⊑ᵒnil) ⊑ᵒnil)
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑var {Γ} {Γ'} {Σ} {Σ'} {x} {T} {T'} Γ∋x Γ'∋x)
  using _ , Γ'∋x' , T⊑T' ← ⊑ᴳ-apply Γ⊑Γ' Γ∋x
  rewrite ∈Γ-same Γ'∋x Γ'∋x'
  = ⊢var Γ∋x , ⊢var Γ'∋x' , T⊑T'
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑lam {T = T} {T' = T'} ⊑t T⊑T')
  using (⊢t , ⊢t' , S⊑S') ← ⊑t→⊢t (⊑ᴳcons Γ⊑Γ' T⊑T') Σ⊑Σ' ⊑t
  = ⊢lam ⊢t , ⊢lam ⊢t' , ⊑ᵒctor (⊑ᵒcons T⊑T' (⊑ᵒcons S⊑S' ⊑ᵒnil))
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑app ⊑t₁ ⊑t₂ ▹₁ ▹₁')
  using ⊢t₂ , ⊢t₂' , T⊑T' ← ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t₂
  with ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t₁ | ▹₁ | ▹₁'
... | ⊢t₁ , ⊢t₁' , ⊑ᵒ⋆ | ▹⇨ | ▹⇨⋆ = ⊢app ⊢t₁ ⊢t₂ ▹⇨ , ⊢app ⊢t₁' ⊢t₂' ▹⇨⋆ , ⊑ᵒ⋆
... | ⊢t₁ , ⊢t₁' , ⊑ᵒ⋆ | ▹⇨⋆ | ▹⇨⋆ = ⊢app ⊢t₁ ⊢t₂ ▹⇨⋆ , ⊢app ⊢t₁' ⊢t₂' ▹⇨⋆ , ⊑ᵒ⋆
... | ⊢t₁ , ⊢t₁' , ⊑ᵒctor (⊑ᵒcons x (⊑ᵒcons x₁ _)) | ▹⇨ | ▹⇨ = ⊢app ⊢t₁ ⊢t₂ ▹⇨ , ⊢app ⊢t₁' ⊢t₂' ▹⇨ , x₁
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑ref ⊑t)
  using (⊢t , ⊢t' , T⊑T') ← ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t
  = ⊢ref ⊢t , ⊢ref ⊢t' , ⊑ᵒctor (⊑ᵒcons T⊑T' (⊑ᵒcons T⊑T' ⊑ᵒnil))
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑deref ⊑t ▹₁ ▹₁')
  with ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t | ▹₁ | ▹₁'
... | ⊢t , ⊢t' , ⊑ᵒ⋆ | ▹Ref | ▹Ref⋆ = ⊢deref ⊢t ▹Ref , ⊢deref ⊢t' ▹Ref⋆ , ⊑ᵒ⋆
... | ⊢t , ⊢t' , ⊑ᵒ⋆ | ▹Ref⋆ | ▹Ref⋆ = ⊢deref ⊢t ▹Ref⋆ , ⊢deref ⊢t' ▹Ref⋆ , ⊑ᵒ⋆
... | ⊢t , ⊢t' , ⊑ᵒctor (⊑ᵒcons x (⊑ᵒcons x₁ _)) | ▹Ref | ▹Ref = ⊢deref ⊢t ▹Ref , ⊢deref ⊢t' ▹Ref , x₁
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑assign ⊑t₁ ⊑t₂ ▹₁ ▹₁')
  using ⊢t₂ , ⊢t₂' , T⊑T' ← ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t₂
  with ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t₁ | ▹₁ | ▹₁'
... | ⊢t₁ , ⊢t₁' , ⊑ᵒ⋆ | ▹Ref | ▹Ref⋆ = ⊢assign ⊢t₁ ⊢t₂ ▹Ref , ⊢assign ⊢t₁' ⊢t₂' ▹Ref⋆ , ⊑ᵒprim
... | ⊢t₁ , ⊢t₁' , ⊑ᵒ⋆ | ▹Ref⋆ | ▹Ref⋆ = ⊢assign ⊢t₁ ⊢t₂ ▹Ref⋆ , ⊢assign ⊢t₁' ⊢t₂' ▹Ref⋆ , ⊑ᵒprim
... | ⊢t₁ , ⊢t₁' , ⊑ᵒctor x | ▹Ref | ▹Ref = ⊢assign ⊢t₁ ⊢t₂ ▹Ref , ⊢assign ⊢t₁' ⊢t₂' ▹Ref , ⊑ᵒprim
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑cast ⊑t ⊑P)
  using ⊢t , ⊢t' , T⊑T' ← ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' ⊑t
  using ⊢P , ⊢P' , ⊑T , ⊑S ← ⊑P→⊢P ⊑P
  = ⊢cast ⊢t ⊢P , ⊢cast ⊢t' ⊢P' , ⊑S
-- ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊢⊑error ⊢t' ⊑T)
--   = ⊢error , ⊢t' , ⊑T

⊑-weakening
  : ∀ {Γ Γ' : Context n} {Σ Σ' t t' T T'} {S S'} {x}
  → S ⊑ᵒ S'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  ---------------------------------------------------------------------------------
  → liftΓ Γ x S ∣ liftΓ Γ' x S' ⨾ Σ ∣ Σ' ⊢ lift t x ⊑ lift t' x ⦂ T ⊑ T'
⊑-weakening S⊑S' ⊢⊑int = ⊢⊑int
⊑-weakening S⊑S' ⊢⊑float = ⊢⊑float
⊑-weakening S⊑S' ⊢⊑unit = ⊢⊑unit
⊑-weakening S⊑S' (⊢⊑ptr o∈Σ o∈Σ') = ⊢⊑ptr o∈Σ o∈Σ'
⊑-weakening S⊑S' (⊢⊑var Γ∋y Γ'∋y) = ⊢⊑var (⊢weakening-var Γ∋y) (⊢weakening-var Γ'∋y)
⊑-weakening S⊑S' (⊢⊑lam {T = A} {T' = A'} ⊑t A⊑A') = 
  ⊢⊑lam (⊑-weakening S⊑S' ⊑t) A⊑A'
⊑-weakening S⊑S' (⊢⊑app ⊑t₁ ⊑t₂ ▹₁ ▹₁') = 
  ⊢⊑app (⊑-weakening S⊑S' ⊑t₁) (⊑-weakening S⊑S' ⊑t₂) ▹₁ ▹₁'
⊑-weakening S⊑S' (⊢⊑ref ⊑t) = 
  ⊢⊑ref (⊑-weakening S⊑S' ⊑t)
⊑-weakening S⊑S' (⊢⊑deref ⊑t ▹₁ ▹₁') = 
  ⊢⊑deref (⊑-weakening S⊑S' ⊑t) ▹₁ ▹₁'
⊑-weakening S⊑S' (⊢⊑assign ⊑t₁ ⊑t₂ ▹₁ ▹₁') = 
  ⊢⊑assign (⊑-weakening S⊑S' ⊑t₁) (⊑-weakening S⊑S' ⊑t₂) ▹₁ ▹₁'
⊑-weakening S⊑S' (⊢⊑cast ⊑t ⊑P) = 
  ⊢⊑cast (⊑-weakening S⊑S' ⊑t) ⊑P
-- ⊑-weakening S⊑S' (⊢⊑error ⊢t ⊑T) =
--   ⊢⊑error (⊢weakening ⊢t) ⊑T

⊑-subst
  : ∀ {Γ Γ' : Context n} {Σ Σ' t t' s s' T T' S S' x}
  → Γ ⊑ᴳ Γ'
  → Σ ⊑ˢ Σ'
  → liftΓ Γ x S ∣ liftΓ Γ' x S' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ S ⊑ S'
  ------------------------------------------------------------------------------------
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t [ x ≔ s ] ⊑ t' [ x ≔ s' ] ⦂ T ⊑ T'
⊑-subst ⊑Γ ⊑Σ ⊢⊑int ⊑s = ⊢⊑int
⊑-subst ⊑Γ ⊑Σ ⊢⊑float ⊑s = ⊢⊑float
⊑-subst ⊑Γ ⊑Σ ⊢⊑unit ⊑s = ⊢⊑unit
⊑-subst ⊑Γ ⊑Σ (⊢⊑ptr o∈Σ o∈Σ') ⊑s = ⊢⊑ptr o∈Σ o∈Σ'
⊑-subst {x = fzero} ⊑Γ ⊑Σ (⊢⊑var here here) ⊑s = ⊑s
⊑-subst {x = fzero} ⊑Γ ⊑Σ (⊢⊑var (there y∈Γ) (there y∈Γ')) ⊑s = ⊢⊑var y∈Γ y∈Γ'
⊑-subst {Γ = T ∷ Γ} {Γ' = T' ∷ Γ'} {x = fsuc x} ⊑Γ ⊑Σ (⊢⊑var here here) ⊑s = ⊢⊑var here here
⊑-subst {Γ = T ∷ Γ} {Γ' = T' ∷ Γ'} {x = fsuc x} ⊑Γ ⊑Σ (⊢⊑var {x = fsuc y} (there y∈Γ) (there y∈Γ')) ⊑s
  with x ≟f y
... | yes refl rewrite ∋-lift-refl y∈Γ | ∋-lift-refl y∈Γ' = ⊑s --⊑'-val s⊑s'
... | no x̸≡y = ⊢⊑var (there (subst-neq x y y∈Γ _)) (there (subst-neq x y y∈Γ' _))
⊑-subst ⊑Γ ⊑Σ (⊢⊑lam ⊑t A⊑A') ⊑s
  = ⊢⊑lam (⊑-subst (⊑ᴳcons ⊑Γ A⊑A') ⊑Σ ⊑t (⊑-weakening A⊑A' ⊑s)) A⊑A'
⊑-subst ⊑Γ ⊑Σ (⊢⊑app ⊑t₁ ⊑t₂ ▹₁ ▹₁') ⊑s
  = ⊢⊑app (⊑-subst ⊑Γ ⊑Σ ⊑t₁ ⊑s) (⊑-subst ⊑Γ ⊑Σ ⊑t₂ ⊑s) ▹₁ ▹₁'
⊑-subst ⊑Γ ⊑Σ (⊢⊑ref ⊑t) ⊑s = ⊢⊑ref (⊑-subst ⊑Γ ⊑Σ ⊑t ⊑s)
⊑-subst ⊑Γ ⊑Σ (⊢⊑deref ⊑t ▹₁ ▹₁') ⊑s = ⊢⊑deref (⊑-subst ⊑Γ ⊑Σ ⊑t ⊑s) ▹₁ ▹₁'
⊑-subst ⊑Γ ⊑Σ (⊢⊑assign ⊑t₁ ⊑t₂ ▹₁ ▹₁') ⊑s
  = ⊢⊑assign (⊑-subst ⊑Γ ⊑Σ ⊑t₁ ⊑s) (⊑-subst ⊑Γ ⊑Σ ⊑t₂ ⊑s) ▹₁ ▹₁'
⊑-subst ⊑Γ ⊑Σ (⊢⊑cast ⊑t ⊑P) ⊑s = ⊢⊑cast (⊑-subst ⊑Γ ⊑Σ ⊑t ⊑s) ⊑P
-- ⊑-subst ⊑Γ ⊑Σ (⊢⊑error ⊢t ⊑T) ⊑s = ⊢⊑error (⊢subst-preserv ⊢t (⊑t→⊢t ⊑Γ ⊑Σ ⊑s .proj₂ .proj₁)) ⊑T

⊑-relax
  : ∀ {Γ Γ' : Context n} {Σ Σ' Σ₁ Σ₁' v v' T T'}
  → Σ ⊆ Σ₁
  → Σ' ⊆ Σ₁'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  ---------------------------------------
  → Γ ∣ Γ' ⨾ Σ₁ ∣ Σ₁' ⊢ v ⊑ v' ⦂ T ⊑ T'
⊑-relax ⊆Σ ⊆Σ' ⊢⊑int = ⊢⊑int
⊑-relax ⊆Σ ⊆Σ' ⊢⊑float = ⊢⊑float
⊑-relax ⊆Σ ⊆Σ' ⊢⊑unit = ⊢⊑unit
⊑-relax ⊆Σ ⊆Σ' (⊢⊑ptr o∈Σ o∈Σ') = ⊢⊑ptr (⊆Σ o∈Σ) (⊆Σ' o∈Σ')
⊑-relax ⊆Σ ⊆Σ' (⊢⊑var x∈Γ x∈Γ') = ⊢⊑var x∈Γ x∈Γ'
⊑-relax ⊆Σ ⊆Σ' (⊢⊑lam ⊑t T⊑T') = ⊢⊑lam (⊑-relax ⊆Σ ⊆Σ' ⊑t) T⊑T'
⊑-relax ⊆Σ ⊆Σ' (⊢⊑app ⊑t₁ ⊑t₂ ▹₁ ▹₁') = ⊢⊑app (⊑-relax ⊆Σ ⊆Σ' ⊑t₁) (⊑-relax ⊆Σ ⊆Σ' ⊑t₂) ▹₁ ▹₁'
⊑-relax ⊆Σ ⊆Σ' (⊢⊑ref ⊑t) = ⊢⊑ref (⊑-relax ⊆Σ ⊆Σ' ⊑t)
⊑-relax ⊆Σ ⊆Σ' (⊢⊑deref ⊑t ▹₁ ▹₁') = ⊢⊑deref (⊑-relax ⊆Σ ⊆Σ' ⊑t) ▹₁ ▹₁'
⊑-relax ⊆Σ ⊆Σ' (⊢⊑assign ⊑t₁ ⊑t₂ ▹₁ ▹₁') = ⊢⊑assign (⊑-relax ⊆Σ ⊆Σ' ⊑t₁) (⊑-relax ⊆Σ ⊆Σ' ⊑t₂) ▹₁ ▹₁'
⊑-relax ⊆Σ ⊆Σ' (⊢⊑cast ⊑t ⊑P) = ⊢⊑cast (⊑-relax ⊆Σ ⊆Σ' ⊑t) ⊑P
-- ⊑-relax ⊆Σ ⊆Σ' (⊢⊑error ⊢t ⊑T) = ⊢⊑error (relax-Σ ⊢t ⊆Σ') ⊑T

infix 4 _⨾_⊢_⊑ᵘ_

data _⨾_⊢_⊑ᵘ_ : ∀ (Σ Σ' : HeapContext) (μ μ' : Heap) → Set where
  ⊑ᵘ∅ : Σ-∅ ⨾ Σ-∅ ⊢ μ-∅ ⊑ᵘ μ-∅
  ⊑ᵘnew
    : ∀ {Σ Σ' μ μ' v v' T T'}
    → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
    → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
    → (val : IsValue v)
    → (val' : IsValue v')
    → let o = ∥ μ ∥ in
      let o' = ∥ μ' ∥ in
    -------------------------------------------------------------------------------------
      Σ [ o ⦂ T ] ⨾ Σ' [ o' ⦂ T' ] ⊢ μ [ o ↦ (v , val) ] ⊑ᵘ μ' [ o' ↦ (v' , val') ]
  ⊑ᵘupdate
    : ∀ {Σ Σ' μ μ' m m' v v' T T' o}
    → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
    → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
    → o ⦂ T ∈ Σ
    → o ⦂ T' ∈ Σ'
    → o ↦ m ∈ μ
    → o ↦ m' ∈ μ'
    → (val : IsValue v)
    → (val' : IsValue v')
    -------------------------------------------------------------------------------------
    → Σ ⨾ Σ' ⊢ μ [ o ↦ (v , val) ] ⊑ᵘ μ' [ o ↦ (v' , val') ]


⊑μ→len≡
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → ∥ μ ∥ ≡ ∥ μ' ∥
⊑μ→len≡ ⊑ᵘ∅ = refl
⊑μ→len≡ (⊑ᵘnew ⊑μ _ _ _) rewrite ⊑μ→len≡ ⊑μ = refl
⊑μ→len≡ (⊑ᵘupdate ⊑μ _ _ _ _ _ _ _) rewrite ⊑μ→len≡ ⊑μ = refl

⊑μ→⊑Σ
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → Σ ⊑ˢ Σ'
⊑μ→⊑Σ ⊑ᵘ∅ = ⊑ˢ∅
⊑μ→⊑Σ (⊑ᵘnew ⊑μ ⊑v _ _) rewrite ⊑μ→len≡ ⊑μ = ⊑ˢcons (proj₂ (proj₂ (⊑t→⊢t ⊑ᴳ∅ (⊑μ→⊑Σ ⊑μ) ⊑v))) (⊑μ→⊑Σ ⊑μ)
⊑μ→⊑Σ (⊑ᵘupdate ⊑μ _ _ _ _ _ _ _) = ⊑μ→⊑Σ ⊑μ

⊑μ→⊢μ
  : ∀ {Σ Σ'} {μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  ----------------------
  → Σ ⊢ μ × Σ' ⊢ μ'
⊑μ→⊢μ ⊑ᵘ∅ = (λ ()) , (λ ())
⊑μ→⊢μ (⊑ᵘnew ⊑μ ⊑v _ _)
  using ⊢v , ⊢v' , ⊑T ← ⊑t→⊢t ⊑ᴳ∅ (⊑μ→⊑Σ ⊑μ) ⊑v
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  = ⊢μ-new ⊢v ⊢μ , ⊢μ-new ⊢v' ⊢μ'
⊑μ→⊢μ (⊑ᵘupdate ⊑μ ⊑v o∈Σ o∈Σ' o∈μ o∈μ' _ _)
  using ⊢v , ⊢v' , ⊑T ← ⊑t→⊢t ⊑ᴳ∅ (⊑μ→⊑Σ ⊑μ) ⊑v
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  = ⊢μ-update ⊢v ⊢μ o∈Σ o∈μ , ⊢μ-update ⊢v' ⊢μ' o∈Σ' o∈μ'

⊑ᵘ-apply
  : ∀ {o T T' Σ Σ' μ μ'}
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → o ⦂ T ∈ Σ
  → o ⦂ T' ∈ Σ'
  ------------------------------------
  → ∃[ v ] ∃[ v' ] ∃[ val ] ∃[ val' ]
        o ↦ (v , val) ∈ μ
      × o ↦ (v' , val') ∈ μ'
      × (∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T')
⊑ᵘ-apply {o} {T} {T'} (⊑ᵘnew {Σ} {Σ'} {μ} {μ'} ⊑μ ⊑v _ _) Hereˢ o∈Σ'
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ 
  rewrite ⊑μ→len≡ ⊑μ
  with o∈Σ'
... | Hereˢ
  = _ , _ , _ , _ , Hereᵘ (Data.Nat.Properties.≤-reflexive (sym (⊑μ→len≡ ⊑μ))) , Hereᵘ (≤-reflexive refl)
  , ⊑-relax ⊆₁ ⊆₂ ⊑v
  where
    ⊆₁ : Σ ⊆ Σ [ ∥ μ' ∥ ⦂ T ]
    ⊆₁ rewrite sym (⊑μ→len≡ ⊑μ) = ⊆-new ⊢μ

    ⊆₂ : Σ' ⊆ Σ' [ ∥ μ' ∥ ⦂ T' ]
    ⊆₂ = ⊆-new ⊢μ'
... | Thereˢ <₁ _ = ⊥-elim (<-irrefl refl <₁)
⊑ᵘ-apply (⊑ᵘnew ⊑μ ⊑v _ _) (Thereˢ <₁ o∈Σ) Hereˢ rewrite ⊑μ→len≡ ⊑μ = ⊥-elim (<-irrefl refl <₁)
⊑ᵘ-apply (⊑ᵘnew ⊑μ ⊑v _ _) (Thereˢ <₁ o∈Σ) (Thereˢ <₂ o∈Σ')
  using ⊢μ , ⊢μ' ← ⊑μ→⊢μ ⊑μ
  using _ , _ , _ , _ , o∈μ , o∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  = _ , _ , _ , _ , Thereᵘ (<⇒≢  <₁) o∈μ , Thereᵘ (<⇒≢ <₂) o∈μ'
  , ⊑-relax (⊆-new ⊢μ) (⊆-new ⊢μ') ⊑v
⊑ᵘ-apply {o'} (⊑ᵘupdate {o = o} ⊑μ ⊑v o∈Σ₁ o∈Σ₁' o∈μ o∈μ' _ _) o∈Σ o∈Σ' with o' Data.Nat.≟ o
... | no ne
  using _ , _ , _ , _ , o∈μ , o∈μ' , ⊑v ← ⊑ᵘ-apply ⊑μ o∈Σ o∈Σ'
  = _ , _ , _ , _ , Thereᵘ ne o∈μ , Thereᵘ ne o∈μ' , ⊑v
... | yes refl
  with ∈Σ-det o∈Σ₁ o∈Σ | ∈Σ-det o∈Σ₁' o∈Σ'
... | refl | refl
  = _ , _ , _ , _ , Hereᵘ (<⇒≤ (∈μ→< o∈μ)) , Hereᵘ (<⇒≤ (∈μ→< o∈μ')) , ⊑v

⊑v→is-base-value
  : ∀ {Γ Γ' Σ Σ' v v' T T'}
  → IsBaseValue v
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → IsBaseValue v'
⊑v→is-base-value (bv-int z) ⊢⊑int = bv-int z
⊑v→is-base-value (bv-float f) ⊢⊑float = bv-float f
⊑v→is-base-value bv-unit ⊢⊑unit = bv-unit
⊑v→is-base-value (bv-ptr o) (⊢⊑ptr x x₁) = bv-ptr o
⊑v→is-base-value (bv-lam T t) (⊢⊑lam ⊑v x) = bv-lam _ _

⊑v→is-value
  : ∀ {Γ Γ' Σ Σ' v v' T T'}
  → IsValue v
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → IsValue v'
⊑v→is-value (v-base x) ⊑v = v-base (⊑v→is-base-value x ⊑v)
⊑v→is-value (v-cast x p) (⊢⊑cast ⊑v x₁) = v-cast (⊑v→is-base-value x ⊑v) _

⊑v→is-base-value-rev
  : ∀ {Γ Γ' Σ Σ' v v' T T'}
  → IsBaseValue v'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → IsBaseValue v
⊑v→is-base-value-rev (bv-int z) ⊢⊑int = bv-int z
⊑v→is-base-value-rev (bv-float f) ⊢⊑float = bv-float f
⊑v→is-base-value-rev bv-unit ⊢⊑unit = bv-unit
⊑v→is-base-value-rev (bv-ptr o) (⊢⊑ptr x x₁) = bv-ptr o
⊑v→is-base-value-rev (bv-lam T t) (⊢⊑lam ⊑v x) = bv-lam _ _

⊑v→is-value-rev
  : ∀ {Γ Γ' Σ Σ' v v' T T'}
  → IsValue v'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → IsValue v
⊑v→is-value-rev (v-base x) ⊑v = v-base (⊑v→is-base-value-rev x ⊑v)
⊑v→is-value-rev (v-cast x p) (⊢⊑cast ⊑v x₁) = v-cast (⊑v→is-base-value-rev x ⊑v) _


infix 4 _⊑ᴱ_

data _⊑ᴱ_ : EContext → EContext → Set where
  ⊑ᴱ-hole : ec-hole ⊑ᴱ ec-hole
  ⊑ᴱ-app-l : ∀ {E E' Γ Γ' Σ Σ' s s' T T'}
    → E ⊑ᴱ E'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ T ⊑ T'
    → ec-app-l E s ⊑ᴱ ec-app-l E' s'
  ⊑ᴱ-app-r : ∀ {E E' s s' Γ Γ' Σ Σ' v v' T T'}
    → IsValue s
    → IsValue s'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ T ⊑ T'
    → E ⊑ᴱ E'
    → ec-app-r s v E ⊑ᴱ ec-app-r s' v' E'
  ⊑ᴱ-ref : ∀ {E E'}
    → E ⊑ᴱ E'
    → ec-ref E ⊑ᴱ ec-ref E'
  ⊑ᴱ-deref : ∀ {E E'}
    → E ⊑ᴱ E'
    → ec-deref E ⊑ᴱ ec-deref E'
  ⊑ᴱ-assign-l : ∀ {E E' Γ Γ' Σ Σ' s s' T T'}
    → E ⊑ᴱ E'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ T ⊑ T'
    → ec-assign-l E s ⊑ᴱ ec-assign-l E' s'
  ⊑ᴱ-assign-r : ∀ {E E' s s' Γ Γ' Σ Σ' v v' T T'}
    → IsValue s
    → IsValue s'
    → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ T ⊑ T'
    → E ⊑ᴱ E'
    → ec-assign-r s v E ⊑ᴱ ec-assign-r s' v' E'
  ⊑ᴱ-cast : ∀ {E E' p p'}
    → E ⊑ᴱ E'
    → ec-cast E p ⊑ᴱ ec-cast E' p'

⊑-plug-any :
  ∀ {Γ Γ' Σ Σ' T T' E E' t t'}
  → E ⊑ᴱ E'
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ plug E t ⊑ plug E' t' ⦂ T ⊑ T'
  → ∃[ S ] ∃[ S' ]
    ( Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ S ⊑ S'
    × ∀ {t₁ t₁' Σ₁ Σ₁'}
      → Σ ⊆ Σ₁
      → Σ' ⊆ Σ₁'
      → Γ ∣ Γ' ⨾ Σ₁ ∣ Σ₁' ⊢ t₁ ⊑ t₁' ⦂ S ⊑ S'
      → Γ ∣ Γ' ⨾ Σ₁ ∣ Σ₁' ⊢ plug E t₁ ⊑ plug E' t₁' ⦂ T ⊑ T'
    )
⊑-plug-any ⊑ᴱ-hole ⊑plug = _ , _ , ⊑plug , λ ⊆Σ ⊆Σ' ⊑t₁ → ⊑t₁
⊑-plug-any (⊑ᴱ-app-l E⊑E' ⊑s) (⊢⊑app ⊑plug ⊑s' ▹₁ ▹₁')
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → 
      ⊢⊑app (f ⊆Σ ⊆Σ' ⊑t₁) (⊑-relax ⊆Σ ⊆Σ' ⊑s') ▹₁ ▹₁'
⊑-plug-any (⊑ᴱ-app-r v v' ⊑s E⊑E') (⊢⊑app ⊑v ⊑plug ▹₁ ▹₁')
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → 
      ⊢⊑app (⊑-relax ⊆Σ ⊆Σ' ⊑v) (f ⊆Σ ⊆Σ' ⊑t₁) ▹₁ ▹₁'
⊑-plug-any (⊑ᴱ-ref E⊑E') (⊢⊑ref ⊑plug)
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → ⊢⊑ref (f ⊆Σ ⊆Σ' ⊑t₁)
⊑-plug-any (⊑ᴱ-deref E⊑E') (⊢⊑deref ⊑plug ▹₁ ▹₁')
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → ⊢⊑deref (f ⊆Σ ⊆Σ' ⊑t₁) ▹₁ ▹₁'
⊑-plug-any (⊑ᴱ-assign-l E⊑E' ⊑s) (⊢⊑assign ⊑plug ⊑s' ▹₁ ▹₁')
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → 
      ⊢⊑assign (f ⊆Σ ⊆Σ' ⊑t₁) (⊑-relax ⊆Σ ⊆Σ' ⊑s') ▹₁ ▹₁'
⊑-plug-any (⊑ᴱ-assign-r v v' ⊑s E⊑E') (⊢⊑assign ⊑v ⊑plug ▹₁ ▹₁')
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → 
      ⊢⊑assign (⊑-relax ⊆Σ ⊆Σ' ⊑v) (f ⊆Σ ⊆Σ' ⊑t₁) ▹₁ ▹₁'
⊑-plug-any (⊑ᴱ-cast E⊑E') (⊢⊑cast ⊑plug ⊑P)
  using S , S' , ⊑t , f ← ⊑-plug-any E⊑E' ⊑plug
  = S , S' , ⊑t , λ ⊆Σ ⊆Σ' ⊑t₁ → ⊢⊑cast (f ⊆Σ ⊆Σ' ⊑t₁) ⊑P

-- ⊑-is-plug : ∀ {E Γ Γ' Σ Σ' T T' t s}
--   → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ plug E t ⊑ s ⦂ T ⊑ T'
--   → ∃[ E' ] ∃[ t' ] (Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ plug E t ⊑ plug E' t' ⦂ T ⊑ T' × E ⊑ᴱ E')
-- ⊑-is-plug {ec-hole} ⊑t = ec-hole , _ , ⊑t , ⊑ᴱ-hole
-- ⊑-is-plug {ec-app-l E s} (⊢⊑app ⊑plug ⊑s' ▹₁ ▹₁')
--   with ⊑-is-plug {E} ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-app-l E' _ , t' , ⊢⊑app ⊑plug' ⊑s' ▹₁ ▹₁' , ⊑ᴱ-app-l E⊑E' ⊑s'
-- ⊑-is-plug {ec-app-r v vIsVal E} (⊢⊑app ⊑v ⊑plug ▹₁ ▹₁')
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-app-r _ (⊑v→is-value vIsVal ⊑v) E' , t' , ⊢⊑app ⊑v ⊑plug' ▹₁ ▹₁' , ⊑ᴱ-app-r vIsVal (⊑v→is-value vIsVal ⊑v) ⊑v E⊑E'
-- ⊑-is-plug {ec-ref E} (⊢⊑ref ⊑plug)
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-ref E' , t' , ⊢⊑ref ⊑plug' , ⊑ᴱ-ref E⊑E'
-- ⊑-is-plug {ec-deref E} (⊢⊑deref ⊑plug ▹₁ ▹₁')
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-deref E' , t' , ⊢⊑deref ⊑plug' ▹₁ ▹₁' , ⊑ᴱ-deref E⊑E'
-- ⊑-is-plug {ec-assign-l E s} (⊢⊑assign ⊑plug ⊑s' ▹₁ ▹₁')
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-assign-l E' _ , t' , ⊢⊑assign ⊑plug' ⊑s' ▹₁ ▹₁' , ⊑ᴱ-assign-l E⊑E' ⊑s'
-- ⊑-is-plug {ec-assign-r v vIsVal E} (⊢⊑assign ⊑v ⊑plug ▹₁ ▹₁')
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-assign-r _ (⊑v→is-value vIsVal ⊑v) E' , t' , ⊢⊑assign ⊑v ⊑plug' ▹₁ ▹₁' , ⊑ᴱ-assign-r vIsVal (⊑v→is-value vIsVal ⊑v) ⊑v E⊑E'
-- ⊑-is-plug {ec-cast E p} (⊢⊑cast ⊑plug ⊑P)
--   with ⊑-is-plug ⊑plug
-- ... | (E' , t' , ⊑plug' , E⊑E')
--   = ec-cast E' _ , t' , ⊢⊑cast ⊑plug' ⊑P , ⊑ᴱ-cast E⊑E'

⊑-is-plug : ∀ {E Γ Γ' Σ Σ' T T' t s}
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ plug E t ⊑ s ⦂ T ⊑ T'
  → ∃[ E' ] ∃[ t' ] (s ≡ plug E' t' × E ⊑ᴱ E')
⊑-is-plug {ec-hole} ⊑t = ec-hole , _ , refl , ⊑ᴱ-hole
⊑-is-plug {ec-app-l E s} (⊢⊑app ⊑plug ⊑s' ▹₁ ▹₁')
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-app-l E' _ , t' , refl , ⊑ᴱ-app-l E⊑E' ⊑s'
⊑-is-plug {ec-app-r v vIsVal E} (⊢⊑app ⊑v ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-app-r _ (⊑v→is-value vIsVal ⊑v) E' , t' , refl , ⊑ᴱ-app-r vIsVal (⊑v→is-value vIsVal ⊑v) ⊑v E⊑E'
⊑-is-plug {ec-ref E} (⊢⊑ref ⊑plug)
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-ref E' , t' , refl , ⊑ᴱ-ref E⊑E'
⊑-is-plug {ec-deref E} (⊢⊑deref ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-deref E' , t' , refl , ⊑ᴱ-deref E⊑E'
⊑-is-plug {ec-assign-l E s} (⊢⊑assign ⊑plug ⊑s' ▹₁ ▹₁')
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-assign-l E' _ , t' , refl , ⊑ᴱ-assign-l E⊑E' ⊑s'
⊑-is-plug {ec-assign-r v vIsVal E} (⊢⊑assign ⊑v ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-assign-r _ (⊑v→is-value vIsVal ⊑v) E' , t' , refl , ⊑ᴱ-assign-r vIsVal (⊑v→is-value vIsVal ⊑v) ⊑v E⊑E'
⊑-is-plug {ec-cast E p} (⊢⊑cast ⊑plug ⊑P)
  with ⊑-is-plug ⊑plug
... | (E' , t' , refl , E⊑E') = ec-cast E' _ , t' , refl , ⊑ᴱ-cast E⊑E'

⊑-is-plug-rev : ∀ {E' Γ Γ' Σ Σ' T T' t s'}
  → Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ t ⊑ plug E' s' ⦂ T ⊑ T'
  → ∃[ E ] ∃[ s ] (t ≡ plug E s × E ⊑ᴱ E' × ∃[ S ] ∃[ S' ] Γ ∣ Γ' ⨾ Σ ∣ Σ' ⊢ s ⊑ s' ⦂ S ⊑ S')
⊑-is-plug-rev {ec-hole} ⊑s = ec-hole , _ , refl , ⊑ᴱ-hole , _ , _ , ⊑s
⊑-is-plug-rev {ec-app-l E' s'} (⊢⊑app ⊑plug ⊑s' ▹₁ ▹₁')
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-app-l E _ , t' , refl , ⊑ᴱ-app-l E⊑E' ⊑s' , _ , _ , ⊑t
⊑-is-plug-rev {ec-app-r v' v'IsVal E'} (⊢⊑app ⊑v ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-app-r _ (⊑v→is-value-rev v'IsVal ⊑v) E , t' , refl , ⊑ᴱ-app-r (⊑v→is-value-rev v'IsVal ⊑v) v'IsVal ⊑v E⊑E' , _ , _ , ⊑t
⊑-is-plug-rev {ec-ref E'} (⊢⊑ref ⊑plug)
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-ref E , t' , refl , ⊑ᴱ-ref E⊑E' , _ , _ , ⊑t
⊑-is-plug-rev {ec-deref E'} (⊢⊑deref ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-deref E , t' , refl , ⊑ᴱ-deref E⊑E' , _ , _ , ⊑t
⊑-is-plug-rev {ec-assign-l E' s'} (⊢⊑assign ⊑plug ⊑s' ▹₁ ▹₁')
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-assign-l E _ , t' , refl , ⊑ᴱ-assign-l E⊑E' ⊑s' , _ , _ , ⊑t
⊑-is-plug-rev {ec-assign-r v' v'IsVal E'} (⊢⊑assign ⊑v ⊑plug ▹₁ ▹₁')
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-assign-r _ (⊑v→is-value-rev v'IsVal ⊑v) E , t' , refl , 
     ⊑ᴱ-assign-r (⊑v→is-value-rev v'IsVal ⊑v) v'IsVal ⊑v E⊑E' , _ , _ , ⊑t
⊑-is-plug-rev {ec-cast E' p} (⊢⊑cast ⊑plug ⊑P)
  with ⊑-is-plug-rev ⊑plug
... | (E , t' , refl , E⊑E' , _ , _ , ⊑t)
  = ec-cast E _ , t' , refl , ⊑ᴱ-cast E⊑E' , _ , _ , ⊑t