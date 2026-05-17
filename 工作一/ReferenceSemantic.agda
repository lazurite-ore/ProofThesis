open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl)
open import Data.Integer using (ℤ)
open import Data.Float using (Float)
open import Data.Fin using (Fin; punchIn; punchOut) renaming (suc to fsuc; zero to fzero; _≟_ to _≟f_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe
open import Data.Unit using (tt) renaming (⊤ to True)
open import Data.Vec
open import Data.List using (List) renaming ([] to []list; _∷_ to _∷list_)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; refl)
open import Function using (case_of_)
import Level


module ReferenceSemantic where

open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import OpenElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import PartialSemantic {{reference-impl}}

open import ReferenceSyntax
open import ReferenceAux
open import ReferenceTyping

cast-value : PPair → (t : Term 0) → IsValue t → Maybe (∃[ s ] IsValue s)
cast-value P t (v-base bv) = just (tm-cast t P , v-cast bv P)
cast-value P₂ (tm-cast t P₁) (v-cast bv P₁) = P₁ ⨾ P₂ >>= λ P → just (tm-cast t P , v-cast bv P)

data LegalFunc : Term 0 → PPair → PPair → PPair → Set where
  legalFunc
    : ∀ {T t P₁ P₂ P₃ P₄}
    → LegalFunc (tm-lam T t) ((P₁ ⇨ᵖ  P₂) , (P₃ ⇨ᵖ P₄)) (P₃ , P₁) (P₂ , P₄)
  legalFunc？
    : ∀ {T t P₁ P₂ P₃ P₄}
    → LegalFunc (tm-lam T t) ((P₁ ⇨ᵖ  P₂) , (P₃ ⇨′ P₄) ？) (P₃ ？ , P₁) (P₂ , P₄ ？)

data LegalRef : Term 0 → PPair → PPair → PPair → Set where
  legalRef
    : ∀ {o P₁ P₂ P₃ P₄}
    → LegalRef (tm-ptr o) (PRef⟨ P₁ ∥ P₂ ⟩ , PRef⟨ P₃ ∥ P₄ ⟩) (P₃ , P₁) (P₂ , P₄)
  legalRef？
    : ∀ {o P₁ P₂ P₃ P₄}
    → LegalRef (tm-ptr o) (PRef⟨ P₁ ∥ P₂ ⟩ , Ref′⟨ P₃ ∥ P₄ ⟩ ？) (P₃ ？ , P₁) (P₂ , P₄ ？)

infix 4 _∣_⟶_∣_

-- 小步语义
data _∣_⟶_∣_ : Heap → Term 0 → Heap → Term 0 → Set where

  -- β-规约
  step-β
    : ∀ {t v} {T : OpenElement} {μ : Heap}
    → IsValue v
    → μ ∣ tm-app (tm-lam T t) v ⟶ μ ∣ (t [ fzero ≔ v ])

  -- β-规约
  step-β-cast
    : ∀ {v₁ v₂} {P Parg Pret} {μ : Heap}
    → IsValue v₂
    → LegalFunc v₁ P Parg Pret
    → μ ∣ tm-app (tm-cast v₁ P) v₂ ⟶ μ ∣ tm-cast (tm-app v₁ (tm-cast v₂ Parg)) Pret
  
  -- 分配引用
  step-ref
    : ∀ {v μ}
    → (val : IsValue v)
    → let o = ∥ μ ∥ in
      μ ∣ tm-ref v ⟶ (μ [ o ↦ (v , val) ]) ∣ tm-ptr o

  step-deref
    : ∀ {o v val μ}
    → o ↦ (v , val) ∈ μ
    → μ ∣ tm-deref (tm-ptr o) ⟶ μ ∣ v
  
  step-deref-cast
    : ∀ {v P Pin Pout μ}
    → LegalRef v P Pin Pout
    → μ ∣ tm-deref (tm-cast v P) ⟶ μ ∣ tm-cast (tm-deref v) Pout
  
  step-assign
    : ∀ {o v v₁ val₁ μ}
    → (val : IsValue v)
    → o ↦ (v₁ , val₁) ∈ μ
    → μ ∣ tm-assign (tm-ptr o) v ⟶ μ [ o ↦ (v , val) ] ∣ tm-unit

  step-assign-cast
    : ∀ {v₁ v₂ μ P Pin Pout}
    → IsValue v₂
    → LegalRef v₁ P Pin Pout
    → μ ∣ tm-assign (tm-cast v₁ P) v₂ ⟶ μ ∣ tm-assign v₁ (tm-cast v₂ Pin)
  
  step-cast
    : ∀ {P μ v v₁ val₁}
    → (val : IsValue v)
    → cast-value P v val ≡ just (v₁ , val₁)
    → μ ∣ tm-cast v P ⟶ μ ∣ v₁

  -- 上下文规则
  step-ctx
    : ∀ {E t μ t' μ'}
    → μ ∣ t ⟶ μ' ∣ t'
    → μ ∣ plug E t ⟶ μ' ∣ plug E t'

infix 4 _∣_⟶ᵉ_∣_

-- 小步语义
data _∣_⟶ᵉ_∣_ : Heap → Term 0 → Heap → Term 0 → Set where

  step-ctx-err-step
    : ∀ {E t μ}
    → μ ∣ t ⟶ᵉ μ ∣ tm-error
    → μ ∣ plug E t ⟶ᵉ μ ∣ tm-error

  step-ctx-err
    : ∀ {E μ}
    → μ ∣ plug E tm-error ⟶ᵉ μ ∣ tm-error
  
  step-cast-err
    : ∀ {P μ v}
    → (val : IsValue v)
    → cast-value P v val ≡ nothing
    → μ ∣ tm-cast v P ⟶ᵉ μ ∣ tm-error

  step-β-cast-err
    : ∀ {v₁ v₂} {P} {μ : Heap}
    → IsValue (tm-cast v₁ P)
    → IsValue v₂
    → ¬ (∃[ Parg ] ∃[ Pret ] LegalFunc v₁ P Parg Pret)
    → μ ∣ tm-app (tm-cast v₁ P) v₂ ⟶ᵉ μ ∣ tm-error
  
  step-deref-err
    : ∀ {v P μ}
    → IsValue (tm-cast v P)
    → ¬ (∃[ Pin ] ∃[ Pout ] LegalRef v P Pin Pout)
    → μ ∣ tm-deref (tm-cast v P) ⟶ᵉ μ ∣ tm-error
  
  step-assign-cast-err
    : ∀ {v₁ v₂ μ P}
    → IsValue (tm-cast v₁ P)
    → IsValue v₂
    → ¬ (∃[ Pin ] ∃[ Pout ] LegalRef v₁ P Pin Pout)
    → μ ∣ tm-assign (tm-cast v₁ P) v₂ ⟶ᵉ μ ∣ tm-error

cast-is-cast
  : ∀ {P₁ P₂ P v val v₁ val₁}
  → P₁ ⨾ P₂ ≡ just P
  → cast-value P₂ (tm-cast v P₁) val ≡ just (v₁ , val₁)
  → v₁ ≡ tm-cast v P
cast-is-cast {r₁ , p₁} {r₂ , p₂} {val = v-cast _ _} eq₁ eq₂ with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
cast-is-cast {r₁ , p₁} {r₂ , p₂} {val = v-cast _ _} refl refl | yes _ = refl
cast-is-cast {r₁ , p₁} {r₂ , p₂} {val = v-cast _ _} () eq₂ | no _
