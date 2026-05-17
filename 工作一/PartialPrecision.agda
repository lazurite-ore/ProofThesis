open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; updateAt; _[_]≔_; _[_]=_; map; zip)
open import Data.Vec.Relation.Unary.All using (All) renaming ([] to []All; _∷_ to _∷All_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic renaming (⊤ to True)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; inspect; [_]; module ≡-Reasoning)
open import Function using (case_of_)

open import Depends

module PartialPrecision {{ 𝓓 : Depends }} where

open import ClosedElement
open import OpenElement
open import PartialElement
open import PartialSemantic

infix 4 _⊑ᵒ_

infix 4 _⊑ᵒvec_

data _⊑ᵒ_ : OpenElement → OpenElement → Set

data _⊑ᵒvec_ : ∀ {n} → Vec OpenElement n → Vec OpenElement n → Set where
  ⊑ᵒnil : [] ⊑ᵒvec []
  ⊑ᵒcons
    : ∀ {n} {A B : OpenElement} {As Bs : Vec OpenElement n}
    → A ⊑ᵒ B
    → As ⊑ᵒvec Bs
    → (A ∷ As) ⊑ᵒvec (B ∷ Bs)

data _⊑ᵒ_ where
  
  ⊑ᵒ⋆ : ∀ {A} → A ⊑ᵒ ⋆
  
  ⊑ᵒ⊤ : ⊤ᵒ ⊑ᵒ ⊤ᵒ
  
  ⊑ᵒ⊥ : ⊥ᵒ ⊑ᵒ ⊥ᵒ
  
  ⊑ᵒprim : ∀ {x} → primᵒ x ⊑ᵒ primᵒ x
  
  ⊑ᵒctor : ∀ {f xs ys} 
    → xs ⊑ᵒvec ys
    → ctorᵒ f xs ⊑ᵒ ctorᵒ f ys


infix 4 ⊢_⊑ᵖ_⦂_⊑_
infix 4 ⊢_⊑ʳ_⦂_⊑_
data ⊢_⊑ᵖ_⦂_⊑_ : PartialElement → PartialElement → OpenElement → OpenElement → Set
data ⊢_⊑ʳ_⦂_⊑_ : PartialElement → PartialElement → OpenElement → OpenElement → Set

infix 4 _⊢_⊑ᵖvec_⦂_⊑_
infix 4 _⊢_⊑ʳvec_⦂_⊑_

data _⊢_⊑ᵖvec_⦂_⊑_ : ∀ {n} (vars : Vec Variance n) (ps₁ ps₂ : Vec PartialElement n) (es₁ es₂ : Vec OpenElement n) → Set where
  ⊢⊑ᵖvec-nil : [] ⊢ [] ⊑ᵖvec [] ⦂ [] ⊑ []
  ⊢⊑ᵖvec-cov
    : ∀ {n} {vars : Vec Variance n} {p₁ p₂ e₁ e₂ ps₁ ps₂ es₁ es₂}
    → ⊢ p₁ ⊑ᵖ p₂ ⦂ e₁ ⊑ e₂
    → vars ⊢ ps₁ ⊑ᵖvec ps₂ ⦂ es₁ ⊑ es₂
    → Covariant ∷ vars ⊢ p₁ ∷ ps₁ ⊑ᵖvec p₂ ∷ ps₂ ⦂ e₁ ∷ es₁ ⊑ e₂ ∷ es₂
  ⊢⊑ᵖvec-ctv
    : ∀ {n} {vars : Vec Variance n} {r₁ r₂ e₁ e₂ ps₁ ps₂ es₁ es₂}
    → ⊢ r₁ ⊑ʳ r₂ ⦂ e₁ ⊑ e₂
    → vars ⊢ ps₁ ⊑ᵖvec ps₂ ⦂ es₁ ⊑ es₂
    → Contravariant ∷ vars ⊢ r₁ ∷ ps₁ ⊑ᵖvec r₂ ∷ ps₂ ⦂ e₁ ∷ es₁ ⊑ e₂ ∷ es₂

data _⊢_⊑ʳvec_⦂_⊑_ : ∀ {n} (vars : Vec Variance n) (ps₁ ps₂ : Vec PartialElement n) (es₁ es₂ : Vec OpenElement n) → Set where
  ⊢⊑ʳvec-nil : [] ⊢ [] ⊑ʳvec [] ⦂ [] ⊑ []
  ⊢⊑ʳvec-cov
    : ∀ {n} {vars : Vec Variance n} {r₁ r₂ e₁ e₂ ps₁ ps₂ es₁ es₂}
    → ⊢ r₁ ⊑ʳ r₂ ⦂ e₁ ⊑ e₂
    → vars ⊢ ps₁ ⊑ʳvec ps₂ ⦂ es₁ ⊑ es₂
    → Covariant ∷ vars ⊢ r₁ ∷ ps₁ ⊑ʳvec r₂ ∷ ps₂ ⦂ e₁ ∷ es₁ ⊑ e₂ ∷ es₂
  ⊢⊑ʳvec-ctv
    : ∀ {n} {vars : Vec Variance n} {p₁ p₂ e₁ e₂ ps₁ ps₂ es₁ es₂}
    → ⊢ p₁ ⊑ᵖ p₂ ⦂ e₁ ⊑ e₂
    → vars ⊢ ps₁ ⊑ʳvec ps₂ ⦂ es₁ ⊑ es₂
    → Contravariant ∷ vars ⊢ p₁ ∷ ps₁ ⊑ʳvec p₂ ∷ ps₂ ⦂ e₁ ∷ es₁ ⊑ e₂ ∷ es₂


data ⊢_⊑ᵖ_⦂_⊑_ where
  ⊢⊑ᵖ⊤ : ⊢ ⊤ᵖ ⊑ᵖ ⊤ᵖ ⦂ ⊤ᵒ ⊑ ⊤ᵒ
  ⊢⊑ᵖ⊥ : ⊢ ⊥ᵖ ⊑ᵖ ⊥ᵖ ⦂ ⊥ᵒ ⊑ ⊥ᵒ
  ⊢⊑ᵖprim : ∀ {x} → ⊢ primᵖ x ⊑ᵖ primᵖ x ⦂ primᵒ x ⊑ primᵒ x
  ⊢⊑ᵖctor
    : ∀ {f ps₁ ps₂ es₁ es₂}
    → variance f ⊢ ps₁ ⊑ᵖvec ps₂ ⦂ es₁ ⊑ es₂
    → ⊢ ctorᵖ f ps₁ ⊑ᵖ ctorᵖ f ps₂ ⦂ ctorᵒ f es₁ ⊑ ctorᵒ f es₂
  ⊢⊑ᵖ？
    : ∀ {p e ℓ}
    → ℓ ≼ ⌊ p ⌋
    → ⊢ p ⦂ e
    → ⊢ p ⊑ᵖ ℓ ？ ⦂ e ⊑ ⋆
  
data ⊢_⊑ʳ_⦂_⊑_ where
  ⊢⊑ʳ⊤ : ⊢ ⊤ᵖ ⊑ʳ ⊤ᵖ ⦂ ⊤ᵒ ⊑ ⊤ᵒ
  ⊢⊑ʳ⊥ : ⊢ ⊥ᵖ ⊑ʳ ⊥ᵖ ⦂ ⊥ᵒ ⊑ ⊥ᵒ
  ⊢⊑ʳprim : ∀ {x} → ⊢ primᵖ x ⊑ʳ primᵖ x ⦂ primᵒ x ⊑ primᵒ x
  ⊢⊑ʳctor
    : ∀ {f ps₁ ps₂ es₁ es₂}
    → variance f ⊢ ps₁ ⊑ʳvec ps₂ ⦂ es₁ ⊑ es₂
    → ⊢ ctorᵖ f ps₁ ⊑ʳ ctorᵖ f ps₂ ⦂ ctorᵒ f es₁ ⊑ ctorᵒ f es₂
  ⊢⊑ʳ？
    : ∀ {p e ℓ}
    → ⌊ p ⌋ ≼ ℓ
    → ⊢ p ⦂ e
    → ⊢ p ⊑ʳ ℓ ？ ⦂ e ⊑ ⋆

infix 4 ⊢_⊑ᴾ_⦂_⊑_

⊢_⊑ᴾ_⦂_⊑_ : PPair → PPair → Coercion → Coercion → Set
⊢ (r₁ , p₁) ⊑ᴾ (r₂ , p₂) ⦂ ⟨ T₁ ⇒ S₁ ⟩ ⊑ ⟨ T₂ ⇒ S₂ ⟩
  = ⊢ᴾ (r₁ , p₁) ⦂ ⟨ T₁ ⇒ S₁ ⟩
  × ⊢ᴾ (r₂ , p₂) ⦂ ⟨ T₂ ⇒ S₂ ⟩
  × ⊢ r₁ ⊑ʳ r₂ ⦂ T₁ ⊑ T₂
  × ⊢ p₁ ⊑ᵖ p₂ ⦂ S₁ ⊑ S₂

⊑p→⊢p
  : ∀ {p p' T T'}
  → ⊢ p ⊑ᵖ p' ⦂ T ⊑ T'
  → ⊢ p ⦂ T
  × ⊢ p' ⦂ T'
  × T ⊑ᵒ T'

⊑r→⊢r
  : ∀ {r r' T T'}
  → ⊢ r ⊑ʳ r' ⦂ T ⊑ T'
  → ⊢ r ⦂ T
  × ⊢ r' ⦂ T'
  × T ⊑ᵒ T'

⊑p→⊢p-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ es₁ es₂}
  → vars ⊢ ps₁ ⊑ᵖvec ps₂ ⦂ es₁ ⊑ es₂
  → All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps₁ es₁)
  × All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps₂ es₂)
  × es₁ ⊑ᵒvec es₂
⊑p→⊢p-vec {_} {[]} ⊢⊑ᵖvec-nil = []All , []All , ⊑ᵒnil
⊑p→⊢p-vec {_} {_ ∷ _} {_ ∷ _} {_ ∷ _} {_ ∷ _} {_ ∷ _} (⊢⊑ᵖvec-cov x ⊑p)
  using ⊢p₁ , ⊢p₂ , ⊑e ← ⊑p→⊢p x
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑p→⊢p-vec ⊑p
  = ⊢p₁ ∷All ⊢ps₁ , ⊢p₂ ∷All ⊢ps₂ , ⊑ᵒcons ⊑e ⊑es
⊑p→⊢p-vec {_} {_ ∷ _} {_ ∷ _} {_ ∷ _} {_ ∷ _} {_ ∷ _} (⊢⊑ᵖvec-ctv x ⊑p)
  using ⊢r₁ , ⊢r₂ , ⊑e ← ⊑r→⊢r x
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑p→⊢p-vec ⊑p
  = ⊢r₁ ∷All ⊢ps₁ , ⊢r₂ ∷All ⊢ps₂ , ⊑ᵒcons ⊑e ⊑es


⊑r→⊢r-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ es₁ es₂}
  → vars ⊢ ps₁ ⊑ʳvec ps₂ ⦂ es₁ ⊑ es₂
  → All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps₁ es₁)
  × All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps₂ es₂)
  × es₁ ⊑ᵒvec es₂
⊑r→⊢r-vec {_} {[]} ⊢⊑ʳvec-nil = []All , []All , ⊑ᵒnil
⊑r→⊢r-vec {_} {Covariant ∷ vars} {r₁ ∷ ps₁} {r₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} (⊢⊑ʳvec-cov x ⊑r)
  using ⊢r₁ , ⊢r₂ , ⊑e ← ⊑r→⊢r x
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑r→⊢r-vec ⊑r
  = (⊢r₁ ∷All ⊢ps₁) , (⊢r₂ ∷All ⊢ps₂) , ⊑ᵒcons ⊑e ⊑es
⊑r→⊢r-vec {_} {Contravariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} (⊢⊑ʳvec-ctv x ⊑r)
  using ⊢p₁ , ⊢p₂ , ⊑e ← ⊑p→⊢p x
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑r→⊢r-vec ⊑r
  = (⊢p₁ ∷All ⊢ps₁) , (⊢p₂ ∷All ⊢ps₂) , ⊑ᵒcons ⊑e ⊑es

⊑p→⊢p ⊢⊑ᵖ⊤ = ⊢⊤ , ⊢⊤ , ⊑ᵒ⊤
⊑p→⊢p ⊢⊑ᵖ⊥ = ⊢⊥ , ⊢⊥ , ⊑ᵒ⊥
⊑p→⊢p ⊢⊑ᵖprim = ⊢prim , ⊢prim , ⊑ᵒprim
⊑p→⊢p (⊢⊑ᵖctor x)
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑p→⊢p-vec x
  = ⊢ctor ⊢ps₁ , ⊢ctor ⊢ps₂ , ⊑ᵒctor ⊑es
⊑p→⊢p (⊢⊑ᵖ？ x x₁) = x₁ , ⊢? _ , ⊑ᵒ⋆

⊑r→⊢r ⊢⊑ʳ⊤ = ⊢⊤ , ⊢⊤ , ⊑ᵒ⊤
⊑r→⊢r ⊢⊑ʳ⊥ = ⊢⊥ , ⊢⊥ , ⊑ᵒ⊥
⊑r→⊢r ⊢⊑ʳprim = ⊢prim , ⊢prim , ⊑ᵒprim
⊑r→⊢r (⊢⊑ʳctor x)
  using ⊢ps₁ , ⊢ps₂ , ⊑es ← ⊑r→⊢r-vec x
  = ⊢ctor ⊢ps₁ , ⊢ctor ⊢ps₂ , ⊑ᵒctor ⊑es
⊑r→⊢r (⊢⊑ʳ？ x x₁) = x₁ , ⊢? _ , ⊑ᵒ⋆

⊑P→⊢P
  : ∀ {P P' T S T' S'}
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩
  × ⊢ᴾ P' ⦂ ⟨ T' ⇒ S' ⟩
  × T ⊑ᵒ T'
  × S ⊑ᵒ S'
⊑P→⊢P (⊢P₁ , ⊢P₂ , ⊑r , ⊑p) = ⊢P₁ , ⊢P₂ , ⊑r→⊢r ⊑r .proj₂ .proj₂ , ⊑p→⊢p ⊑p .proj₂ .proj₂

⊢⊑ᵖ→≼ : ∀ {p₁ p₂ S₁ S₂} → ⊢ p₁ ⊑ᵖ p₂ ⦂ S₁ ⊑ S₂ → ⌊ p₂ ⌋ ≼ ⌊ p₁ ⌋
⊢⊑ʳ→≼ : ∀ {r₁ r₂ S₁ S₂} → ⊢ r₁ ⊑ʳ r₂ ⦂ S₁ ⊑ S₂ → ⌊ r₁ ⌋ ≼ ⌊ r₂ ⌋

⊢⊑ᵖ→≼-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ es₁ es₂}
  → vars ⊢ ps₁ ⊑ᵖvec ps₂ ⦂ es₁ ⊑ es₂
  --------------------------------------------------
  → AllVariance vars ⌊ ps₂ ⌋-vec ⌊ ps₁ ⌋-vec
⊢⊑ᵖ→≼-vec {_} {[]} {[]} {[]} {[]} {[]} ⊑₁ = nil
⊢⊑ᵖ→≼-vec {_} {Covariant ∷ vars} {_ ∷ ps₁} {_ ∷ ps₂} {_ ∷ es₁} {_ ∷ es₂} (⊢⊑ᵖvec-cov ⊑₁ ⊑₂) = cons (⊢⊑ᵖ→≼ ⊑₁) (⊢⊑ᵖ→≼-vec ⊑₂)
⊢⊑ᵖ→≼-vec {_} {Contravariant ∷ vars} {_ ∷ ps₁} {_ ∷ ps₂} {_ ∷ es₁} {_ ∷ es₂} (⊢⊑ᵖvec-ctv ⊑₁ ⊑₂) = cons (⊢⊑ʳ→≼ ⊑₁) (⊢⊑ᵖ→≼-vec ⊑₂)

⊢⊑ʳ→≼-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ es₁ es₂}
  → vars ⊢ ps₁ ⊑ʳvec ps₂ ⦂ es₁ ⊑ es₂
  --------------------------------------------------
  → AllVariance vars ⌊ ps₁ ⌋-vec ⌊ ps₂ ⌋-vec
⊢⊑ʳ→≼-vec {_} {[]} {[]} {[]} {[]} {[]} ⊑₁ = nil
⊢⊑ʳ→≼-vec {_} {Covariant ∷ vars} {_ ∷ ps₁} {_ ∷ ps₂} {_ ∷ es₁} {_ ∷ es₂} (⊢⊑ʳvec-cov ⊑₁ ⊑₂) = cons (⊢⊑ʳ→≼ ⊑₁) (⊢⊑ʳ→≼-vec ⊑₂)
⊢⊑ʳ→≼-vec {_} {Contravariant ∷ vars} {_ ∷ ps₁} {_ ∷ ps₂} {_ ∷ es₁} {_ ∷ es₂} (⊢⊑ʳvec-ctv ⊑₁ ⊑₂) = cons (⊢⊑ᵖ→≼ ⊑₁) (⊢⊑ʳ→≼-vec ⊑₂)


⊢⊑ᵖ→≼ ⊢⊑ᵖ⊤ = ≼-⊤
⊢⊑ᵖ→≼ ⊢⊑ᵖ⊥ = ≼-⊥
⊢⊑ᵖ→≼ ⊢⊑ᵖprim = ≼-prim ≤-refl
⊢⊑ᵖ→≼ (⊢⊑ᵖctor x) = ≼-ctor (⊢⊑ᵖ→≼-vec x)
⊢⊑ᵖ→≼ (⊢⊑ᵖ？ x x₁) = x

⊢⊑ʳ→≼ ⊢⊑ʳ⊤ = ≼-⊤
⊢⊑ʳ→≼ ⊢⊑ʳ⊥ = ≼-⊥
⊢⊑ʳ→≼ ⊢⊑ʳprim = ≼-prim ≤-refl
⊢⊑ʳ→≼ (⊢⊑ʳctor x) = ≼-ctor (⊢⊑ʳ→≼-vec x)
⊢⊑ʳ→≼ (⊢⊑ʳ？ x x₁) = x


lemmaᵖ
  : ∀ {p₁ p₁' p₂ p₂' r₂ r₂' T₁ T₁' T₂ T₂'}
  → ⊢ᴾ r₂ , p₂ ⦂ ⟨ T₁ ⇒ T₂ ⟩
  → ⊢ᴾ r₂' , p₂' ⦂ ⟨ T₁' ⇒ T₂' ⟩
  → ⊢ p₁ ⊑ᵖ p₁' ⦂ T₁ ⊑ T₁'
  → ⊢ p₂ ⊑ᵖ p₂' ⦂ T₂ ⊑ T₂'
  → ⌊ p₁ ⌋ ≼ ⌊ r₂ ⌋
  → ⌊ p₁' ⌋ ≼ ⌊ r₂' ⌋
  --------------------------------------------
  → ⊢ ⌊ p₁ ⌋ ⊔ p₂ ⊑ᵖ ⌊ p₁' ⌋ ⊔ p₂' ⦂ T₂ ⊑ T₂'
lemmaᵖ {p₁} {p₁'} {p₂} {p₂'} (⊢Pc x x₁ x₂) (⊢Pc x₃ x₄ x₅) ⊑₁ ⊑₂ ≼₁ ≼₂
  rewrite ⊔-≼ {p₂} {⌊ p₁ ⌋} (≼-trans ≼₁ x₂) | ⊔-≼ {p₂'} {⌊ p₁' ⌋} (≼-trans ≼₂ x₅)
  = ⊑₂
lemmaᵖ {p₁} {p₁'} {p₂} {p₂'} (⊢Pc x x₁ x₂) ⊢P? ⊑₁ (⊢⊑ᵖ？ x₃ x₄) ≼₁ ≼₂
  rewrite ⊥-⋎-ident ⌊ p₁' ⌋
  = ⊢⊑ᵖ？ hole (merge-lemma-1 ⌊ p₁ ⌋ x₁ (≼-trans ≼₁ x₂))
  where
    hole : ⌊ p₁' ⌋ ≼ ⌊ ⌊ p₁ ⌋ ⊔ p₂ ⌋
    hole rewrite ⌊⌋-⊔ ⌊ p₁ ⌋ p₂ = ≼-trans (⊢⊑ᵖ→≼ ⊑₁) (⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋)
lemmaᵖ {p₁} {p₁'} {p₂} {p₂'} ⊢P? (⊢Pc x x₁ x₂) ⊑₁ (⊢⊑ᵖ？ ≼-⊥ x₄) ≼₁ ≼₂
  rewrite ⊥-⋎-ident ⌊ p₁ ⌋ | ⊥-⋎-ident ⌊ p₁' ⌋
  = ⊢⊑ᵖ？ (⊢⊑ᵖ→≼ ⊑₁) (⊢? _)
lemmaᵖ {p₁} {p₁'} {p₂} {p₂'} ⊢P? ⊢P? ⊑₁ ⊑₂ ≼₁ ≼₂
  rewrite ⊥-⋎-ident ⌊ p₁ ⌋ | ⊥-⋎-ident ⌊ p₁' ⌋
  = ⊢⊑ᵖ？ (⊢⊑ᵖ→≼ ⊑₁) (⊢? _)



lemmaʳ
  : ∀ {r₁ r₁' r₂ r₂' p₁ p₁' T₁ T₁' T₂ T₂'}
  → ⊢ᴾ r₁ , p₁ ⦂ ⟨ T₁ ⇒ T₂ ⟩
  → ⊢ᴾ r₁' , p₁' ⦂ ⟨ T₁' ⇒ T₂' ⟩
  → ⊢ r₁ ⊑ʳ r₁' ⦂ T₁ ⊑ T₁'
  → ⊢ r₂ ⊑ʳ r₂' ⦂ T₂ ⊑ T₂'
  → ⌊ p₁ ⌋ ≼ ⌊ r₂ ⌋
  → ⌊ p₁' ⌋ ≼ ⌊ r₂' ⌋
  --------------------------------------------
  → ⊢ ⌊ r₂ ⌋ ⊓ r₁ ⊑ʳ ⌊ r₂' ⌋ ⊓ r₁' ⦂ T₁ ⊑ T₁'
lemmaʳ {r₁} {r₁'} {r₂} {r₂'} (⊢Pc x x₁ x₂) (⊢Pc x₃ x₄ x₅) ⊑₁ ⊑₂ ≼₁ ≼₂
  rewrite ⊓-≼ {r₁} {⌊ r₂ ⌋} (≼-trans x₂ ≼₁) | ⊓-≼ {r₁'} {⌊ r₂' ⌋} (≼-trans x₅ ≼₂)
  = ⊑₁
lemmaʳ {r₁} {r₂ = r₂} {r₂' = ℓ ？} (⊢Pc x x₁ x₂) ⊢P? ⊑₁ (⊢⊑ʳ？ x₃ x₄) ≼₁ ≼₂
  rewrite ⊤-⋏-ident ℓ
  = ⊢⊑ʳ？ hole (merge-lemma-2 ⌊ r₂ ⌋ x (≼-trans x₂ ≼₁))
  where
    hole : ⌊ ⌊ r₂ ⌋ ⊓ r₁ ⌋ ≼ ℓ
    hole rewrite ⌊⌋-⊓ ⌊ r₂ ⌋ r₁ = ≼-trans (⋏-≼-left ⌊ r₂ ⌋ ⌊ r₁ ⌋) x₃
lemmaʳ {r₂ = r₂} {r₂' = r₂'} ⊢P? (⊢Pc x x₁ x₂) (⊢⊑ʳ？ ≼-⊤ x₄) ⊑₂ ≼₁ ≼₂ --= {!   !}
  rewrite ⊤-⋏-ident ⌊ r₂ ⌋ | ⊤-⋏-ident ⌊ r₂' ⌋
  = ⊢⊑ʳ？ (⊢⊑ʳ→≼ ⊑₂) (⊢? _)
lemmaʳ {r₂ = r₂} {r₂' = r₂'} ⊢P? ⊢P? ⊑₁ ⊑₂ ≼₁ ≼₂
  rewrite ⊤-⋏-ident ⌊ r₂ ⌋ | ⊤-⋏-ident ⌊ r₂' ⌋
  = ⊢⊑ʳ？ (⊢⊑ʳ→≼ ⊑₂) (⊢? _)
 
merge-precision-1
  : ∀ {P₁ P₂ P₁' P₂' P T₁ T₂ T₃ T₁' T₂' T₃'}
  → ⊢ P₁ ⊑ᴾ P₁' ⦂ ⟨ T₁ ⇒ T₂ ⟩ ⊑ ⟨ T₁' ⇒ T₂' ⟩
  → ⊢ P₂ ⊑ᴾ P₂' ⦂ ⟨ T₂ ⇒ T₃ ⟩ ⊑ ⟨ T₂' ⇒ T₃' ⟩
  → P₁ ⨾ P₂ ≡ just P
  ---------------------------------------------------
  → ∃[ P' ]
      P₁' ⨾ P₂' ≡ just P'
    × ⊢ P ⊑ᴾ P' ⦂ ⟨ T₁ ⇒ T₃ ⟩ ⊑ ⟨ T₁' ⇒ T₃' ⟩
merge-precision-1 {r₁ , p₁} {r₂ , p₂} {r₁' , p₁'} {r₂' , p₂'} {r , p} (⊢P₁ , ⊢P₁' , ⊑r₁ , ⊑p₁) (⊢P₂ , ⊢P₂' , ⊑r₂ , ⊑p₂) mg
  using p₁'≼p₁ ← ⊢⊑ᵖ→≼ ⊑p₁
  using p₂'≼p₂ ← ⊢⊑ᵖ→≼ ⊑p₂
  using r₁≼r₁' ← ⊢⊑ʳ→≼ ⊑r₁
  using r₂≼r₂' ← ⊢⊑ʳ→≼ ⊑r₂
  using p₁≼r₂ ← merge→≼ mg
  using p₁'≼r₂' ← ≼-mono-≼ p₁≼r₂ p₁'≼p₁ r₂≼r₂'
  with ≼→merge {r₁'} {r₂'} {p₁'} {p₂'} p₁'≼r₂'
... | (_ , _) , mg'
  with merge-result mg | merge-result mg'
... | refl , refl | refl , refl
  = _ , mg'
  , pres ⊢P₁ ⊢P₂ mg
  , pres ⊢P₁' ⊢P₂' mg'
  , lemmaʳ ⊢P₁ ⊢P₁' ⊑r₁ ⊑r₂ p₁≼r₂ p₁'≼r₂'
  , lemmaᵖ ⊢P₂ ⊢P₂' ⊑p₁ ⊑p₂ p₁≼r₂ p₁'≼r₂'


merge-precision-2
  : ∀ {P₁ P₂ P₁' P₂' T₁ T₂ T₃ T₁' T₂' T₃'}
  → ⊢ P₁ ⊑ᴾ P₁' ⦂ ⟨ T₁ ⇒ T₂ ⟩ ⊑ ⟨ T₁' ⇒ T₂' ⟩
  → ⊢ P₂ ⊑ᴾ P₂' ⦂ ⟨ T₂ ⇒ T₃ ⟩ ⊑ ⟨ T₂' ⇒ T₃' ⟩
  → P₁' ⨾ P₂' ≡ nothing
  ---------------------------------------------------
  → P₁ ⨾ P₂ ≡ nothing
merge-precision-2 {r₁ , p₁} {r₂ , p₂} {r₁' , p₁'} {r₂' , p₂'} (⊢P₁ , ⊢P₁' , ⊑r₁ , ⊑p₁) (⊢P₂ , ⊢P₂' , ⊑r₂ , ⊑p₂) mg'
  using p₁'≼p₁ ← ⊢⊑ᵖ→≼ ⊑p₁
  using p₂'≼p₂ ← ⊢⊑ᵖ→≼ ⊑p₂
  using r₁≼r₁' ← ⊢⊑ʳ→≼ ⊑r₁
  using r₂≼r₂' ← ⊢⊑ʳ→≼ ⊑r₂
  using p₁'⋠r₂' ← merge-fail→⋠ mg'
  = ⋠→merge-fail (⋠-mono-⋠ p₁'⋠r₂' p₁'≼p₁ r₂≼r₂')