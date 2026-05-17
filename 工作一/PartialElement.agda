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

module PartialElement {{ 𝓓 : Depends }} where

open import ClosedElement
open import OpenElement

to-open : ClosedElement → OpenElement

to-open-vec : ∀ {n} → Vec ClosedElement n → Vec OpenElement n
to-open-vec [] = []
to-open-vec (x ∷ v) = to-open x ∷ to-open-vec v

to-open ⊤ = ⊤ᵒ
to-open ⊥ = ⊥ᵒ
to-open (prim x) = primᵒ x
to-open (ctor f x) = ctorᵒ f (to-open-vec x)

data PartialElement : Set where
  ⊤ᵖ    : PartialElement
  ⊥ᵖ    : PartialElement
  primᵖ : Carrier → PartialElement
  ctorᵖ : (f : Constructor) → Vec PartialElement (arity f) → PartialElement
  _？ : ClosedElement → PartialElement


⌊_⌋ : PartialElement → ClosedElement

⌊_⌋-vec : ∀ {n} → Vec PartialElement n → Vec ClosedElement n
⌊ [] ⌋-vec = []
⌊ x ∷ v ⌋-vec = ⌊ x ⌋ ∷ ⌊ v ⌋-vec

⌊ ⊤ᵖ ⌋ = ⊤
⌊ ⊥ᵖ ⌋ = ⊥
⌊ primᵖ x ⌋ = prim x
⌊ ctorᵖ f ps ⌋ = ctor f ⌊ ps ⌋-vec
⌊ ℓ ？ ⌋ = ℓ


⌊_⌋⁻¹ : ClosedElement → PartialElement

⌊_⌋⁻¹-vec : ∀ {n} → Vec ClosedElement n → Vec PartialElement n
⌊ [] ⌋⁻¹-vec = []
⌊ x ∷ v ⌋⁻¹-vec = ⌊ x ⌋⁻¹ ∷ ⌊ v ⌋⁻¹-vec

⌊ ⊤ ⌋⁻¹ = ⊤ᵖ
⌊ ⊥ ⌋⁻¹ = ⊥ᵖ
⌊ prim x ⌋⁻¹ = primᵖ x
⌊ ctor f ps ⌋⁻¹ = ctorᵖ f ⌊ ps ⌋⁻¹-vec

⌊⌋-inverse : ∀ (ℓ : ClosedElement) → ⌊ ⌊ ℓ ⌋⁻¹ ⌋ ≡ ℓ

⌊⌋-vec-inverse : ∀ {n} (ps : Vec ClosedElement n) → ⌊ ⌊ ps ⌋⁻¹-vec ⌋-vec ≡ ps
⌊⌋-vec-inverse [] = refl
⌊⌋-vec-inverse (x ∷ ps) = cong₂ _∷_ (⌊⌋-inverse x) (⌊⌋-vec-inverse ps)

⌊⌋-inverse ⊤ = refl
⌊⌋-inverse ⊥ = refl
⌊⌋-inverse (prim x) = refl
⌊⌋-inverse (ctor f ps) = cong (ctor f) (⌊⌋-vec-inverse ps)

-- ⌊_⌋ᴿ : RawElement → ClosedElement

-- ⌊_⌋-vec : ∀ {n} → Vec PartialElement n → Vec ClosedElement n
-- ⌊ [] ⌋-vec = []
-- ⌊ x ∷ v ⌋-vec = ⌊ x ⌋ ∷ ⌊ v ⌋-vec

-- ⌊ ⊤ᵖ ⌋ᴿ = ⊤
-- ⌊ ⊥ᵖ ⌋ᴿ = ⊥
-- ⌊ primᵖ x ⌋ᴿ = prim x
-- ⌊ ctorᵖ f x ⌋ᴿ = ctor f ⌊ x ⌋-vec
-- ⌊ r ？ ⌋ = ⌊ r ⌋ᴿ
-- ⌊ r ！ ⌋ = ⌊ r ⌋ᴿ


⌊⌋-vec→map
  : ∀ {n} → (v : Vec PartialElement n) → ⌊ v ⌋-vec ≡ map ⌊_⌋ v
⌊⌋-vec→map [] = refl
⌊⌋-vec→map (x ∷ v) = cong (⌊ x ⌋ ∷_) (⌊⌋-vec→map v)

PPair : Set
PPair = PartialElement × PartialElement

infix 6 _⊔_
infix 7 _⊓_
-- infix 6 _⊔ʳ_
-- infix 7 _⊓ʳ_

_⊔_ : ClosedElement → PartialElement → PartialElement
_⊓_ : ClosedElement → PartialElement → PartialElement
-- _⊔ʳ_ : RawElement → RawElement → RawElement
-- _⊓ʳ_ : RawElement → RawElement → RawElement

⊔-vec : ∀ {n} (vars : Vec Variance n) → Vec ClosedElement n → Vec PartialElement n → Vec PartialElement n
⊓-vec : ∀ {n} (vars : Vec Variance n) → Vec ClosedElement n → Vec PartialElement n → Vec PartialElement n


ℓ₁ ⊔ (ℓ₂ ？) = (ℓ₁ ⋎ ℓ₂) ？
ℓ ⊔ ⊤ᵖ = ⊤ᵖ
ℓ ⊔ ⊥ᵖ = ⌊ ℓ ⌋⁻¹
⊤ ⊔ _ = ⊤ᵖ
⊥ ⊔ p = p
prim x ⊔ primᵖ y with x ∨ y
... | just z = primᵖ z
... | nothing = ⊤ᵖ
ctor f xs ⊔ ctorᵖ g ys with f ≟-ctor g
... | no _ = ⊤ᵖ
... | yes refl = ctorᵖ f (⊔-vec (variance f) xs ys)
_ ⊔ _ = ⊤ᵖ

ℓ₁ ⊓ (ℓ₂ ？) = (ℓ₁ ⋏ ℓ₂) ？
ℓ ⊓ ⊤ᵖ = ⌊ ℓ ⌋⁻¹
ℓ ⊓ ⊥ᵖ = ⊥ᵖ
⊤ ⊓ p = p
⊥ ⊓ _ = ⊥ᵖ
prim x ⊓ primᵖ y with x ∧ y
... | just z = primᵖ z
... | nothing = ⊥ᵖ
ctor f xs ⊓ ctorᵖ g ys with f ≟-ctor g
... | no _ = ⊥ᵖ
... | yes refl = ctorᵖ f (⊓-vec (variance f) xs ys)
_ ⊓ _ = ⊥ᵖ

-- ⊤ᵖ ⊔ _ = ⊤ᵖ
-- _ ⊔ ⊤ᵖ = ⊤ᵖ
-- ⊥ᵖ ⊔ p = p
-- p ⊔ ⊥ᵖ = p
-- primᵖ x ⊔ primᵖ y with x ∨ y
-- ... | just z = primᵖ z
-- ... | nothing = ⊤ᵖ
-- ctorᵖ f xs ⊔ ctorᵖ g ys with f ≟-ctor g
-- ... | no _ = ⊤ᵖ
-- ... | yes refl = ctorᵖ f (⊔-vec (variance f) xs ys)
-- p₁ ⊔ p₂ ？ = (p₁ ⊔ p₂) ？
-- p₁ ？ ⊔ p₂ = p₁ ⊔ p₂
-- p₁ ⊔ p₂ = ⊤ᵖ

-- ⊤ᵖ ⊓ p = p
-- p ⊓ ⊤ᵖ = p
-- ⊥ᵖ ⊓ _ = ⊥ᵖ
-- _ ⊓ ⊥ᵖ = ⊥ᵖ
-- primᵖ x ⊓ primᵖ y with x ∧ y
-- ... | just z = primᵖ z
-- ... | nothing = ⊥ᵖ
-- ctorᵖ f xs ⊓ ctorᵖ g ys with f ≟-ctor g
-- ... | no _ = ⊥ᵖ
-- ... | yes refl = ctorᵖ f (⊓-vec (variance f) xs ys)
-- p₁ ⊓ p₂ ？ = (p₁ ⊓ p₂) ？
-- p₁ ？ ⊓ p₂ = p₁ ⊓ p₂
-- p₁ ⊓ p₂ = ⊥ᵖ


⊔-vec [] [] [] = []
⊔-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⊔ y) ∷ ⊔-vec vars xs ys
⊔-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⊓ y) ∷ ⊔-vec vars xs ys

⊓-vec [] [] [] = []
⊓-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⊓ y) ∷ ⊓-vec vars xs ys
⊓-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⊔ y) ∷ ⊓-vec vars xs ys

-- data Is？ : PartialElement → Set where
--   is？ : ∀ p → Is？ (p ？)

-- Not？ : PartialElement → Set
-- Not？ p = ¬ (Is？ p)

-- data Not？ : PartialElement → Set where
--   not？-⊤ᵖ    : Not？ ⊤ᵖ
--   not？-⊥ᵖ    : Not？ ⊥ᵖ
--   not？-primᵖ : (x : Carrier) → Not？ (primᵖ x)
--   not？-ctorᵖ : (f : Constructor) → (ps : Vec PartialElement (arity f)) → Not？ (ctorᵖ f ps)

-- ⌊⌋⁻¹-not？ : ∀ ℓ → Not？ ⌊ ℓ ⌋⁻¹
-- ⌊⌋⁻¹-not？ ⊤ = λ ()
-- ⌊⌋⁻¹-not？ ⊥ = λ ()
-- ⌊⌋⁻¹-not？ (prim x) = λ ()
-- ⌊⌋⁻¹-not？ (ctor f x) = λ ()

-- is？-dec : ∀ p → Dec (Is？ p)
-- is？-dec ⊤ᵖ = no (λ ())
-- is？-dec ⊥ᵖ = no (λ ())
-- is？-dec (primᵖ x) = no (λ ())
-- is？-dec (ctorᵖ f x) = no (λ ())
-- is？-dec (x ？) = yes (is？ x)

-- ⌊ ⊤ ⌋⁻¹-not？ = not？-⊤ᵖ
-- ⌊ ⊥ ⌋⁻¹-not？ = not？-⊥ᵖ
-- ⌊ prim x ⌋⁻¹-not？ = not？-primᵖ x
-- ⌊ ctor f x ⌋⁻¹-not？ = not？-ctorᵖ f ⌊ x ⌋⁻¹-vec

-- ⊔-not？ : ∀ ℓ {p} → Not？ p → Not？ (ℓ ⊔ p)
-- ⊔-not？ ⊤ {p} not = {!   !}
-- ⊔-not？ ⊥ not = {!   !}
-- ⊔-not？ (prim x) not = {!   !}
-- ⊔-not？ (ctor f x) not = {!   !}

-- ⊔-not？ ℓ not？-⊤ᵖ = not？-⊤ᵖ
-- ⊔-not？ ℓ not？-⊥ᵖ = ⌊ ℓ ⌋⁻¹-not？
-- ⊔-not？ ⊤ (not？-primᵖ x) = not？-⊤ᵖ
-- ⊔-not？ ⊥ (not？-primᵖ x) = not？-primᵖ x
-- ⊔-not？ (prim x) (not？-primᵖ y) with x ∨ y
-- ... | just z = not？-primᵖ z
-- ... | nothing = not？-⊤ᵖ
-- ⊔-not？ (ctor f x₁) (not？-primᵖ x) = not？-⊤ᵖ
-- ⊔-not？ ⊤ (not？-ctorᵖ f ps) = not？-⊤ᵖ
-- ⊔-not？ ⊥ (not？-ctorᵖ f ps) = not？-ctorᵖ f ps
-- ⊔-not？ (prim x) (not？-ctorᵖ f ps) = not？-⊤ᵖ
-- ⊔-not？ (ctor f x) (not？-ctorᵖ g ps) with f ≟-ctor g
-- ... | yes refl = not？-ctorᵖ f (⊔-vec (API.variance f) x ps)
-- ... | no _ = not？-⊤ᵖ

-- ⊓-not? : ∀ ℓ {p} → Not？ p → Not？ (ℓ ⊓ p)
-- ⊓-not? ℓ not？-⊤ᵖ = ⌊ ℓ ⌋⁻¹-not？
-- ⊓-not? ℓ not？-⊥ᵖ = not？-⊥ᵖ
-- ⊓-not? ⊤ (not？-primᵖ x) = not？-primᵖ x
-- ⊓-not? ⊥ (not？-primᵖ x) = not？-⊥ᵖ
-- ⊓-not? (prim x) (not？-primᵖ y) with x ∧ y
-- ... | just z = not？-primᵖ z
-- ... | nothing = not？-⊥ᵖ
-- ⊓-not? (ctor f x₁) (not？-primᵖ x) = not？-⊥ᵖ
-- ⊓-not? ⊤ (not？-ctorᵖ f ps) = not？-ctorᵖ f ps
-- ⊓-not? ⊥ (not？-ctorᵖ f ps) = not？-⊥ᵖ
-- ⊓-not? (prim x) (not？-ctorᵖ f ps) = not？-⊥ᵖ
-- ⊓-not? (ctor f x) (not？-ctorᵖ g ps) with f ≟-ctor g
-- ... | yes refl = not？-ctorᵖ f (⊓-vec (API.variance f) x ps)
-- ... | no _ = not？-⊥ᵖ

⊤-absorbs-⊔-r : ∀ ℓ → ℓ ⊔ ⊤ᵖ ≡ ⊤ᵖ
⊤-absorbs-⊔-r ⊤ = refl
⊤-absorbs-⊔-r ⊥ = refl
⊤-absorbs-⊔-r (prim x) = refl
⊤-absorbs-⊔-r (ctor f x) = refl

-- ⊤-absorbs-⊔-l-not？ : ∀ {p} → Not？ p → ⊤ ⊔ p ≡ ⊤ᵖ
-- ⊤-absorbs-⊔-l-not？ not？-⊤ᵖ = refl
-- ⊤-absorbs-⊔-l-not？ not？-⊥ᵖ = refl
-- ⊤-absorbs-⊔-l-not？ (not？-primᵖ x) = refl
-- ⊤-absorbs-⊔-l-not？ (not？-ctorᵖ f ps) = refl

⊤-absorbs-⊔-l : ∀ p → ⊤ ⊔ p ≡ ⊤ᵖ ⊎ ⊤ ⊔ p ≡ (⊤ ？)
⊤-absorbs-⊔-l ⊤ᵖ = inj₁ refl
⊤-absorbs-⊔-l ⊥ᵖ = inj₁ refl
⊤-absorbs-⊔-l (primᵖ x) = inj₁ refl
⊤-absorbs-⊔-l (ctorᵖ f x) = inj₁ refl
⊤-absorbs-⊔-l (ℓ ？) = inj₂ refl

⊥-absorbs-⊓-r : ∀ ℓ → ℓ ⊓ ⊥ᵖ ≡ ⊥ᵖ
⊥-absorbs-⊓-r ℓ = refl

⊥-absorbs-⊓-l : ∀ p → ⊥ ⊓ p ≡ ⊥ᵖ ⊎ ⊥ ⊓ p ≡ (⊥ ？)
⊥-absorbs-⊓-l ⊤ᵖ = inj₁ refl
⊥-absorbs-⊓-l ⊥ᵖ = inj₁ refl
⊥-absorbs-⊓-l (primᵖ x) = inj₁ refl
⊥-absorbs-⊓-l (ctorᵖ f x) = inj₁ refl
⊥-absorbs-⊓-l (ℓ ？) = inj₂ (cong _？ (trans (⋏-comm ⊥ ℓ) (⊥-absorbs-⋏ ℓ)))

-- ⊥-absorbs-⊓-l-not？ : ∀ {p} → Not？ p → ⊥ ⊓ p ≡ ⊥ᵖ
-- -- ⊥-absorbs-⊓-l-not？ not？-⊤ᵖ = refl
-- -- ⊥-absorbs-⊓-l-not？ not？-⊥ᵖ = refl
-- -- ⊥-absorbs-⊓-l-not？ (not？-primᵖ x) = refl
-- -- ⊥-absorbs-⊓-l-not？ (not？-ctorᵖ f ps) = refl

⊥-⊔-ident-l : ∀ p → ⊥ ⊔ p ≡ p
⊥-⊔-ident-l ⊤ᵖ = refl
⊥-⊔-ident-l ⊥ᵖ = refl
⊥-⊔-ident-l (primᵖ x) = refl
⊥-⊔-ident-l (ctorᵖ f x) = refl
⊥-⊔-ident-l (ℓ ？) = cong _？ (trans (⋎-comm ⊥ ℓ) (⊥-⋎-ident ℓ))

⊥-⊔-ident-r : ∀ ℓ → ℓ ⊔ ⊥ᵖ ≡ ⌊ ℓ ⌋⁻¹
⊥-⊔-ident-r ℓ = refl

⊤-⊓-ident-l : ∀ p → ⊤ ⊓ p ≡ p
⊤-⊓-ident-l ⊤ᵖ = refl
⊤-⊓-ident-l ⊥ᵖ = refl
⊤-⊓-ident-l (primᵖ x) = refl
⊤-⊓-ident-l (ctorᵖ f x) = refl
⊤-⊓-ident-l (ℓ ？) = refl

⊤-⊓-ident-r : ∀ ℓ → ℓ ⊓ ⊤ᵖ ≡ ⌊ ℓ ⌋⁻¹
⊤-⊓-ident-r ℓ = refl

⊤-⊔⁻¹ : ∀ ℓ → ⊤ ⊔ ⌊ ℓ ⌋⁻¹ ≡ ⊤ᵖ
⊤-⊔⁻¹ ⊤ = refl
⊤-⊔⁻¹ ⊥ = refl
⊤-⊔⁻¹ (prim x) = refl
⊤-⊔⁻¹ (ctor f x) = refl

⊥-⊓⁻¹  : ∀ ℓ → ⊥ ⊓ ⌊ ℓ ⌋⁻¹ ≡ ⊥ᵖ
⊥-⊓⁻¹ ⊤ = refl
⊥-⊓⁻¹ ⊥ = refl
⊥-⊓⁻¹ (prim x) = refl
⊥-⊓⁻¹ (ctor f x) = refl

⌊⌋⁻¹-⋎ : ∀ ℓ₁ ℓ₂ → ⌊ ℓ₁ ⋎ ℓ₂ ⌋⁻¹ ≡ ℓ₁ ⊔ ⌊ ℓ₂ ⌋⁻¹
⌊⌋⁻¹-⋏ : ∀ ℓ₁ ℓ₂ → ⌊ ℓ₁ ⋏ ℓ₂ ⌋⁻¹ ≡ ℓ₁ ⊓ ⌊ ℓ₂ ⌋⁻¹

⌊⌋⁻¹-⋏-vec : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n)
             → ⌊ ⋏-vec vars xs ys ⌋⁻¹-vec ≡ ⊓-vec vars xs ⌊ ys ⌋⁻¹-vec
⌊⌋⁻¹-⋏-vec [] [] [] = refl
⌊⌋⁻¹-⋏-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋⁻¹-⋏ x y) (⌊⌋⁻¹-⋏-vec vars xs ys)
⌊⌋⁻¹-⋏-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋⁻¹-⋎ x y) (⌊⌋⁻¹-⋏-vec vars xs ys)

⌊⌋⁻¹-⋎-vec : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n)
             → ⌊ ⋎-vec vars xs ys ⌋⁻¹-vec ≡ ⊔-vec vars xs ⌊ ys ⌋⁻¹-vec
⌊⌋⁻¹-⋎-vec [] [] [] = refl
⌊⌋⁻¹-⋎-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋⁻¹-⋎ x y) (⌊⌋⁻¹-⋎-vec vars xs ys)
⌊⌋⁻¹-⋎-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋⁻¹-⋏ x y) (⌊⌋⁻¹-⋎-vec vars xs ys)

⌊⌋⁻¹-⋎ ⊤ ℓ₂ = sym (⊤-⊔⁻¹ ℓ₂) --trans (cong ⌊_⌋⁻¹ (⊤-absorbs-⋎ ℓ₂)) (sym (⊤-absorbs-⊔-r ℓ₂))
⌊⌋⁻¹-⋎ ⊥ ℓ₂ = trans (cong ⌊_⌋⁻¹ (trans (⋎-comm ⊥ ℓ₂) (⊥-⋎-ident ℓ₂))) (sym (⊥-⊔-ident-l ⌊ ℓ₂ ⌋⁻¹)) --trans (cong ⌊_⌋⁻¹ (⊥-⋎-ident ℓ₂)) (sym (⊥-⊔-ident-r ℓ₂))
⌊⌋⁻¹-⋎ ℓ₁ ⊤ = cong  ⌊_⌋⁻¹ (⊤-absorbs-⋎ ℓ₁) --trans (cong ⌊_⌋⁻¹ (⋎-comm ℓ₁ ⊤)) (trans (cong ⌊_⌋⁻¹ (⊤-absorbs-⋎ ℓ₁)) refl)
⌊⌋⁻¹-⋎ ℓ₁ ⊥ = cong  ⌊_⌋⁻¹ (⊥-⋎-ident ℓ₁) --trans (cong ⌊_⌋⁻¹ (⊥-⋎-ident ℓ₁)) refl
⌊⌋⁻¹-⋎ (prim x) (prim y) with x ∨ y
... | just z = refl
... | nothing = refl
⌊⌋⁻¹-⋎ (prim x) (ctor f x₁) = refl
⌊⌋⁻¹-⋎ (ctor f xs) (prim x) = refl
⌊⌋⁻¹-⋎ (ctor f xs) (ctor g ys) with f ≟-ctor g
... | no _ = refl
... | yes refl = cong (ctorᵖ f) (⌊⌋⁻¹-⋎-vec (variance f) xs ys)

⌊⌋⁻¹-⋏ ⊤ ℓ₂ = sym (⊤-⊓-ident-l ⌊ ℓ₂ ⌋⁻¹) --trans (cong ⌊_⌋⁻¹ (⊤-⋏-ident ℓ₂)) (sym (⊤-⊓-ident-r ℓ₂))
⌊⌋⁻¹-⋏ ⊥ ℓ₂ = trans (cong ⌊_⌋⁻¹ (trans (⋏-comm ⊥ ℓ₂) (⊥-absorbs-⋏ ℓ₂))) (sym (⊥-⊓⁻¹ ℓ₂)) --trans (cong ⌊_⌋⁻¹ (⊥-absorbs-⋏ ℓ₂)) (sym (⊥-absorbs-⊓-r ℓ₂))
⌊⌋⁻¹-⋏ ℓ₁ ⊤ = cong ⌊_⌋⁻¹ (⊤-⋏-ident ℓ₁) --trans (cong ⌊_⌋⁻¹ (⋏-comm ℓ₁ ⊤)) (trans (cong ⌊_⌋⁻¹ (⊤-⋏-ident ℓ₁)) refl)
⌊⌋⁻¹-⋏ ℓ₁ ⊥ = cong ⌊_⌋⁻¹ (⊥-absorbs-⋏ ℓ₁) --trans (cong ⌊_⌋⁻¹ (⊥-absorbs-⋏ ℓ₁)) refl
⌊⌋⁻¹-⋏ (prim x) (prim y) with x ∧ y
... | just z = refl
... | nothing = refl
⌊⌋⁻¹-⋏ (prim x) (ctor f x₁) = refl
⌊⌋⁻¹-⋏ (ctor f xs) (prim x) = refl
⌊⌋⁻¹-⋏ (ctor f xs) (ctor g ys) with f ≟-ctor g
... | no _ = refl
... | yes refl = cong (ctorᵖ f) (⌊⌋⁻¹-⋏-vec (variance f) xs ys)


⌊⌋-⊔ : ∀ ℓ p → ⌊ ℓ ⊔ p ⌋ ≡ ℓ ⋎ ⌊ p ⌋
⌊⌋-⊓ : ∀ ℓ p → ⌊ ℓ ⊓ p ⌋ ≡ ℓ ⋏ ⌊ p ⌋

-- ⌊⌋-⊔ʳ : ∀ r₁ r₂ → ⌊ r₁ ⊔ʳ r₂ ⌋ᴿ ≡ ⌊ r₁ ⌋ᴿ ⋎ ⌊ r₂ ⌋ᴿ
-- ⌊⌋-⊓ʳ : ∀ r₁ r₂ → ⌊ r₁ ⊓ʳ r₂ ⌋ᴿ ≡ ⌊ r₁ ⌋ᴿ ⋏ ⌊ r₂ ⌋ᴿ

⌊⌋-⊔-vec : ∀ {n} (vars : Vec Variance n) (xs : Vec ClosedElement n) (ys : Vec PartialElement n)
           → ⌊ ⊔-vec vars xs ys ⌋-vec ≡ ⋎-vec vars xs ⌊ ys ⌋-vec
⌊⌋-⊓-vec : ∀ {n} (vars : Vec Variance n) (xs : Vec ClosedElement n) (ys : Vec PartialElement n)
           → ⌊ ⊓-vec vars xs ys ⌋-vec ≡ ⋏-vec vars xs ⌊ ys ⌋-vec


⌊⌋-⊔ ⊤ p with ⊤-absorbs-⊔-l p
... | inj₁ eq = cong ⌊_⌋ eq
... | inj₂ eq = cong ⌊_⌋ eq
⌊⌋-⊔ ⊥ p = trans (cong ⌊_⌋ (⊥-⊔-ident-l p)) (sym (trans (⋎-comm ⊥ ⌊ p ⌋) (⊥-⋎-ident ⌊ p ⌋)))
⌊⌋-⊔ ℓ ⊤ᵖ = sym (⊤-absorbs-⋎ ℓ)
⌊⌋-⊔ ℓ ⊥ᵖ = trans (⌊⌋-inverse ℓ) (sym (⊥-⋎-ident ℓ))
⌊⌋-⊔ (prim x) (primᵖ y) with x ∨ y
... | just z = refl
... | nothing = refl
⌊⌋-⊔ (prim x) (ctorᵖ f x₁) = refl
⌊⌋-⊔ ℓ₁ (ℓ₂ ？) = refl
⌊⌋-⊔ (ctor f x) (primᵖ x₁) = refl
⌊⌋-⊔ (ctor f xs) (ctorᵖ g ys) with f ≟-ctor g
... | no _ = refl
... | yes refl = cong (ctor f) (⌊⌋-⊔-vec (variance f) xs ys)

⌊⌋-⊓ ⊤ p = cong ⌊_⌋ (⊤-⊓-ident-l p)
⌊⌋-⊓ ⊥ p with ⊥-absorbs-⊓-l p
... | inj₁ eq = trans (cong ⌊_⌋ eq) (sym (trans (⋏-comm ⊥ ⌊ p ⌋) (⊥-absorbs-⋏ ⌊ p ⌋)))
... | inj₂ eq = trans (cong ⌊_⌋ eq) (sym (trans (⋏-comm ⊥ ⌊ p ⌋) (⊥-absorbs-⋏ ⌊ p ⌋)))
⌊⌋-⊓ ℓ₁ (ℓ₂ ？) = refl
⌊⌋-⊓ ℓ ⊤ᵖ = trans (⌊⌋-inverse ℓ) (sym (⊤-⋏-ident ℓ))
⌊⌋-⊓ ℓ ⊥ᵖ = sym (⊥-absorbs-⋏ ℓ)
⌊⌋-⊓ (prim x) (primᵖ y) with x ∧ y
... | just z = refl
... | nothing = refl
⌊⌋-⊓ (prim x) (ctorᵖ f y) = refl
⌊⌋-⊓ (ctor f x) (primᵖ x₁) = refl
⌊⌋-⊓ (ctor f xs) (ctorᵖ g ys) with f ≟-ctor g
... | no _ = refl
... | yes refl = cong (ctor f) (⌊⌋-⊓-vec (variance f) xs ys)

⌊⌋-⊔-vec [] [] [] = refl
⌊⌋-⊔-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋-⊔ x y) (⌊⌋-⊔-vec vars xs ys)
⌊⌋-⊔-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (⌊⌋-⊓ x y) (⌊⌋-⊔-vec vars xs ys)

⌊⌋-⊓-vec [] [] [] = refl
⌊⌋-⊓-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
  cong₂ _∷_ (⌊⌋-⊓ x y) (⌊⌋-⊓-vec vars xs ys)
⌊⌋-⊓-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
  cong₂ _∷_ (⌊⌋-⊔ x y) (⌊⌋-⊓-vec vars xs ys)



⊔-assoc : ∀ ℓ p₁ p₂ → ⌊ ℓ ⊔ p₁ ⌋ ⊔ p₂ ≡ ℓ ⊔ (⌊ p₁ ⌋ ⊔ p₂)
⊓-assoc : ∀ ℓ p₁ p₂ → ⌊ ℓ ⊓ p₁ ⌋ ⊓ p₂ ≡ ℓ ⊓ (⌊ p₁ ⌋ ⊓ p₂)

⌊⌋-⊤-⊔ : ∀ p → ⌊ ⊤ ⊔ p ⌋ ≡ ⊤
⌊⌋-⊤-⊔ p with ⊤-absorbs-⊔-l p
... | inj₁ eq = cong ⌊_⌋ eq
... | inj₂ eq = cong ⌊_⌋ eq


⊔-⊤-⊔ : ∀ ℓ p₃ → ⊤ ⊔ p₃ ≡ ℓ ⊔ (⊤ ⊔ p₃)
⊔-⊤-⊔ ℓ ⊤ᵖ = refl
⊔-⊤-⊔ ℓ ⊥ᵖ = refl
⊔-⊤-⊔ ℓ (primᵖ x) = refl
⊔-⊤-⊔ ℓ (ctorᵖ f x) = refl
⊔-⊤-⊔ ℓ (x ？) = cong _？ (sym (⊤-absorbs-⋎ ℓ))

-- ⊤-⊔-⊔ : ∀ ℓ p₃ → ⊤ ⊔ p₃ ≡ ⊤ ⊔ (ℓ ⊔ p₃)
-- ⊤-⊔-⊔ ⊤ p₃ with ⊤-absorbs-⊔-l p₃
-- ... | inj₁ eq rewrite eq = refl
-- ... | inj₂ eq rewrite eq = refl
-- ⊤-⊔-⊔ ⊥ p₃ = cong (⊤ ⊔_) (sym (⊥-⊔-ident-l p₃))
-- ⊤-⊔-⊔ _ ⊤ᵖ = refl
-- ⊤-⊔-⊔ ℓ ⊥ᵖ = sym (⊤-⊔⁻¹ ℓ)
-- ⊤-⊔-⊔ (prim x) (primᵖ y) = {!   !} --sym (⊤-absorbs-⊔-l-not？ (⊔-not？ (prim x) (not？-primᵖ y)))
-- ⊤-⊔-⊔ (prim x) (ctorᵖ f x₁) = refl
-- ⊤-⊔-⊔ (prim x) (x₁ ？) = refl
-- ⊤-⊔-⊔ (ctor f x) (primᵖ x₁) = refl
-- ⊤-⊔-⊔ (ctor f x) (ctorᵖ g x₁) = {!   !} -- sym (⊤-absorbs-⊔-l-not？ (⊔-not？ (ctor f x) (not？-ctorᵖ g x₁)))
-- ⊤-⊔-⊔ (ctor f x) (x₁ ？) = refl

⊔-assoc′ : ∀ ℓ₁ ℓ₂ p → (ℓ₁ ⋎ ℓ₂) ⊔ p ≡ ℓ₁ ⊔ (ℓ₂ ⊔ p)
⊓-assoc′ : ∀ ℓ₁ ℓ₂ p → (ℓ₁ ⋏ ℓ₂) ⊓ p ≡ ℓ₁ ⊓ (ℓ₂ ⊓ p)

⊔-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) (zs : Vec PartialElement n)
                 → ⊔-vec vars (⋎-vec vars xs ys) zs ≡ ⊔-vec vars xs (⊔-vec vars ys zs)
⊔-vec-assoc [] [] [] [] = refl
⊔-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = cong₂ _∷_ (⊔-assoc′ x y z) (⊔-vec-assoc vars xs ys zs)
⊔-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = cong₂ _∷_ (⊓-assoc′ x y z) (⊔-vec-assoc vars xs ys zs)

⊓-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) (zs : Vec PartialElement n)
                 → ⊓-vec vars (⋏-vec vars xs ys) zs ≡ ⊓-vec vars xs (⊓-vec vars ys zs)
⊓-vec-assoc [] [] [] [] = refl
⊓-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
  cong₂ _∷_ (⊓-assoc′ x y z) (⊓-vec-assoc vars xs ys zs)
⊓-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
  cong₂ _∷_ (⊔-assoc′ x y z) (⊓-vec-assoc vars xs ys zs)

⊔-assoc ℓ p₁ p₂ = trans (cong (_⊔ p₂) (⌊⌋-⊔ ℓ p₁)) (⊔-assoc′ ℓ ⌊ p₁ ⌋ p₂)
⊓-assoc ℓ p₁ p₂ = trans (cong (_⊓ p₂) (⌊⌋-⊓ ℓ p₁)) (⊓-assoc′ ℓ ⌊ p₁ ⌋ p₂)

⊔-assoc′ ℓ₁ ℓ₂ ⊤ᵖ = refl
⊔-assoc′ ℓ₁ ℓ₂ (ℓ₃ ？) = cong _？ (sym (⋎-assoc ℓ₁ ℓ₂ ℓ₃))
⊔-assoc′ ⊤ ⊤ ⊥ᵖ = refl
⊔-assoc′ ⊤ ⊥ ⊥ᵖ = refl
⊔-assoc′ ⊤ (prim x) ⊥ᵖ = refl
⊔-assoc′ ⊤ (ctor f x) ⊥ᵖ = refl
⊔-assoc′ ⊥ ⊤ ⊥ᵖ = refl
⊔-assoc′ ⊥ ⊥ ⊥ᵖ = refl
⊔-assoc′ ⊥ (prim x) ⊥ᵖ = refl
⊔-assoc′ ⊥ (ctor f x) ⊥ᵖ = refl
⊔-assoc′ (prim x) ⊤ ⊥ᵖ = refl
⊔-assoc′ (prim x) ⊥ ⊥ᵖ = refl
⊔-assoc′ (prim x) (prim y) ⊥ᵖ with x ∨ y
... | just _ = refl
... | nothing = refl
⊔-assoc′ (prim x) (ctor f x₁) ⊥ᵖ = refl
⊔-assoc′ (ctor f x) ⊤ ⊥ᵖ = refl
⊔-assoc′ (ctor f x) ⊥ ⊥ᵖ = refl
⊔-assoc′ (ctor f x) (prim x₁) ⊥ᵖ = refl
⊔-assoc′ (ctor f x) (ctor g x₁) ⊥ᵖ with f ≟-ctor g
... | yes refl = cong (ctorᵖ f) (⌊⌋⁻¹-⋎-vec (variance f) x x₁)
... | no _ = refl
⊔-assoc′ ⊤ ⊤ (primᵖ x) = refl
⊔-assoc′ ⊤ ⊥ (primᵖ x) = refl
⊔-assoc′ ⊤ (prim x) (primᵖ y) with x ∨ y
... | just _ = refl
... | nothing = refl
⊔-assoc′ ⊤ (ctor f x₁) (primᵖ x) = refl
⊔-assoc′ ⊥ ⊤ (primᵖ x) = refl
⊔-assoc′ ⊥ ⊥ (primᵖ x) = refl
⊔-assoc′ ⊥ (prim x) (primᵖ y) with x ∨ y
... | just _ = refl
... | nothing = refl
⊔-assoc′ ⊥ (ctor f x₁) (primᵖ x) = refl
⊔-assoc′ (prim x₁) ⊤ (primᵖ x) = refl
⊔-assoc′ (prim x₁) ⊥ (primᵖ x) = refl
⊔-assoc′ (prim x) (prim y) (primᵖ z) with x ∨ y | y ∨ z | inspect (x ∨_) y | inspect (y ∨_) z 
⊔-assoc′ (prim x) (prim y) (primᵖ z) | just w | just u | [ eq₁ ] | [ eq₂ ]
  with w ∨ z | x ∨ u | inspect (w ∨_) z | inspect (x ∨_) u
... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong primᵖ (∨-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
⊔-assoc′ (prim x) (prim y) (primᵖ z) | nothing | just w | [ eq₁ ] | [ eq₂ ]
  with x ∨ w | inspect (x ∨_) w
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
⊔-assoc′ (prim x) (prim y) (primᵖ z) | just w | nothing | [ eq₁ ] | [ eq₂ ]
  with w ∨ z | inspect (w ∨_) z
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
⊔-assoc′ (prim x) (prim y) (primᵖ z) | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
⊔-assoc′ (prim x₁) (ctor f x₂) (primᵖ x) = refl
⊔-assoc′ (ctor f x₁) ⊤ (primᵖ x) = refl
⊔-assoc′ (ctor f x₁) ⊥ (primᵖ x) = refl
⊔-assoc′ (ctor f x₁) (prim x) (primᵖ y) with x ∨ y
... | just _ = refl
... | nothing = refl
⊔-assoc′ (ctor f x₁) (ctor g x₂) (primᵖ x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊔-assoc′ ⊤ ⊤ (ctorᵖ f x) = refl
⊔-assoc′ ⊤ ⊥ (ctorᵖ f x) = refl
⊔-assoc′ ⊤ (prim x₁) (ctorᵖ f x) = refl
⊔-assoc′ ⊤ (ctor f x₁) (ctorᵖ g x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊔-assoc′ ⊥ ⊤ (ctorᵖ f x) = refl
⊔-assoc′ ⊥ ⊥ (ctorᵖ f x) = refl
⊔-assoc′ ⊥ (prim x₁) (ctorᵖ f x) = refl
⊔-assoc′ ⊥ (ctor f x₁) (ctorᵖ g x) = sym (⊥-⊔-ident-l (ctor f x₁ ⊔ ctorᵖ g x))
⊔-assoc′ (prim x₁) ⊤ (ctorᵖ f x) = refl
⊔-assoc′ (prim x₁) ⊥ (ctorᵖ f x) = refl
⊔-assoc′ (prim x) (prim y) (ctorᵖ f ps) with x ∨ y
... | just _ = refl
... | nothing = refl
⊔-assoc′ (prim x₁) (ctor f x₂) (ctorᵖ g x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊔-assoc′ (ctor f₁ x₁) ⊤ (ctorᵖ f x) = refl
⊔-assoc′ (ctor f₁ x₁) ⊥ (ctorᵖ f x) = refl
⊔-assoc′ (ctor f₁ x₁) (prim x₂) (ctorᵖ f x) = refl
⊔-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) with f ≟-ctor g
⊔-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) | yes refl with f ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor f
... | yes refl = cong (ctorᵖ f) (⊔-vec-assoc (variance f) xs x x₁) --(⊔-vec-assoc (variance f) xs x x₁)
... | no neq = ⊥-elim (neq refl)
⊔-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) | no neq with g ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor g
... | yes refl = ⊥-elim (neq refl)
... | no neq = refl

⊓-assoc′ ℓ₁ ℓ₂ ⊥ᵖ = refl
⊓-assoc′ ℓ₁ ℓ₂ (ℓ₃ ？) = cong _？ (sym (⋏-assoc ℓ₁ ℓ₂ ℓ₃))
⊓-assoc′ ⊤ ⊤ ⊤ᵖ = refl
⊓-assoc′ ⊤ ⊥ ⊤ᵖ = refl
⊓-assoc′ ⊤ (prim x) ⊤ᵖ = refl
⊓-assoc′ ⊤ (ctor f x) ⊤ᵖ = refl
⊓-assoc′ ⊥ ⊤ ⊤ᵖ = refl
⊓-assoc′ ⊥ ⊥ ⊤ᵖ = refl
⊓-assoc′ ⊥ (prim x) ⊤ᵖ = refl
⊓-assoc′ ⊥ (ctor f x) ⊤ᵖ = refl
⊓-assoc′ (prim x) ⊤ ⊤ᵖ = refl
⊓-assoc′ (prim x) ⊥ ⊤ᵖ = refl
⊓-assoc′ (prim x) (prim y) ⊤ᵖ with x ∧ y
... | just _ = refl
... | nothing = refl
⊓-assoc′ (prim x) (ctor f x₁) ⊤ᵖ = refl
⊓-assoc′ (ctor f x) ⊤ ⊤ᵖ = refl
⊓-assoc′ (ctor f x) ⊥ ⊤ᵖ = refl
⊓-assoc′ (ctor f x) (prim x₁) ⊤ᵖ = refl
⊓-assoc′ (ctor f x) (ctor g x₁) ⊤ᵖ with f ≟-ctor g
... | yes refl = cong (ctorᵖ f) (⌊⌋⁻¹-⋏-vec (variance f) x x₁)
... | no _ = refl
⊓-assoc′ ⊤ ⊤ (primᵖ x) = refl
⊓-assoc′ ⊤ ⊥ (primᵖ x) = refl
⊓-assoc′ ⊤ (prim x) (primᵖ y) with x ∧ y
... | just _ = refl
... | nothing = refl
⊓-assoc′ ⊤ (ctor f x₁) (primᵖ x) = refl
⊓-assoc′ ⊥ ⊤ (primᵖ x) = refl
⊓-assoc′ ⊥ ⊥ (primᵖ x) = refl
⊓-assoc′ ⊥ (prim x) (primᵖ y) with x ∧ y
... | just _ = refl
... | nothing = refl
⊓-assoc′ ⊥ (ctor f x₁) (primᵖ x) = refl
⊓-assoc′ (prim x₁) ⊤ (primᵖ x) = refl
⊓-assoc′ (prim x₁) ⊥ (primᵖ x) = refl
⊓-assoc′ (prim x) (prim y) (primᵖ z) with x ∧ y | y ∧ z | inspect (x ∧_) y | inspect (y ∧_) z 
⊓-assoc′ (prim x) (prim y) (primᵖ z) | just w | just u | [ eq₁ ] | [ eq₂ ]
  with w ∧ z | x ∧ u | inspect (w ∧_) z | inspect (x ∧_) u
... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong primᵖ (∧-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
⊓-assoc′ (prim x) (prim y) (primᵖ z) | nothing | just w | [ eq₁ ] | [ eq₂ ]
  with x ∧ w | inspect (x ∧_) w
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
⊓-assoc′ (prim x) (prim y) (primᵖ z) | just w | nothing | [ eq₁ ] | [ eq₂ ]
  with w ∧ z | inspect (w ∧_) z
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
⊓-assoc′ (prim x) (prim y) (primᵖ z) | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
⊓-assoc′ (prim x₁) (ctor f x₂) (primᵖ x) = refl
⊓-assoc′ (ctor f x₁) ⊤ (primᵖ x) = refl
⊓-assoc′ (ctor f x₁) ⊥ (primᵖ x) = refl
⊓-assoc′ (ctor f x₁) (prim x) (primᵖ y) with x ∧ y
... | just _ = refl
... | nothing = refl
⊓-assoc′ (ctor f x₁) (ctor g x₂) (primᵖ x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊓-assoc′ ⊤ ⊤ (ctorᵖ f x) = refl
⊓-assoc′ ⊤ ⊥ (ctorᵖ f x) = refl
⊓-assoc′ ⊤ (prim x₁) (ctorᵖ f x) = refl
⊓-assoc′ ⊤ (ctor f x₁) (ctorᵖ g x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊓-assoc′ ⊥ ⊤ (ctorᵖ f x) = refl
⊓-assoc′ ⊥ ⊥ (ctorᵖ f x) = refl
⊓-assoc′ ⊥ (prim x₁) (ctorᵖ f x) = refl
⊓-assoc′ ⊥ (ctor f x₁) (ctorᵖ g x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊓-assoc′ (prim x₁) ⊤ (ctorᵖ f x) = refl
⊓-assoc′ (prim x₁) ⊥ (ctorᵖ f x) = refl
⊓-assoc′ (prim x) (prim y) (ctorᵖ f ps) with x ∧ y
... | just _ = refl
... | nothing = refl
⊓-assoc′ (prim x₁) (ctor f x₂) (ctorᵖ g x) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⊓-assoc′ (ctor f₁ x₁) ⊤ (ctorᵖ f x) = refl
⊓-assoc′ (ctor f₁ x₁) ⊥ (ctorᵖ f x) = refl
⊓-assoc′ (ctor f₁ x₁) (prim x₂) (ctorᵖ f x) = refl
⊓-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) with f ≟-ctor g
⊓-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) | yes refl with f ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor f
... | yes refl = cong (ctorᵖ f) (⊓-vec-assoc (variance f) xs x x₁) --(⊓-vec-assoc (variance f) xs x x₁)
... | no neq = ⊥-elim (neq refl)
⊓-assoc′ (ctor f xs) (ctor g x) (ctorᵖ h x₁) | no neq with g ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor g
... | yes refl = ⊥-elim (neq refl)
... | no neq = refl


⊔-≼ : ∀ {p ℓ} → ℓ ≼ ⌊ p ⌋ → ℓ ⊔ p ≡ p
⊓-≼ : ∀ {p ℓ} → ⌊ p ⌋ ≼ ℓ → ℓ ⊓ p ≡ p

⊔-≼-vec
  : ∀ {n} {vars : Vec Variance n} {xs ys}
  → AllVariance vars xs ⌊ ys ⌋-vec
  → ⊔-vec vars xs ys ≡ ys
⊔-≼-vec {_} {[]} {[]} {[]} x = refl
⊔-≼-vec {_} {Covariant ∷ vars} {x₂ ∷ xs} {x₃ ∷ ys} (cons x x₁) = cong₂ _∷_ (⊔-≼ x) (⊔-≼-vec x₁)
⊔-≼-vec {_} {Contravariant ∷ vars} {x₂ ∷ xs} {x₃ ∷ ys} (cons x x₁) = cong₂ _∷_ (⊓-≼ x) (⊔-≼-vec x₁)

⊓-≼-vec
  : ∀ {n} {vars : Vec Variance n} {xs ys}
  → AllVariance vars ⌊ ys ⌋-vec xs
  → ⊓-vec vars xs ys ≡ ys
⊓-≼-vec {_} {[]} {[]} {[]} x = refl
⊓-≼-vec {_} {Covariant ∷ vars} {x₂ ∷ xs} {x₃ ∷ ys} (cons x x₁) = cong₂ _∷_ (⊓-≼ x) (⊓-≼-vec x₁)
⊓-≼-vec {_} {Contravariant ∷ vars} {x₂ ∷ xs} {x₃ ∷ ys} (cons x x₁) = cong₂ _∷_ (⊔-≼ x) (⊓-≼-vec x₁)


⊔-≼ {⊤ᵖ} ≼₁ = refl
⊔-≼ {⊥ᵖ} ≼-⊥ = refl
⊔-≼ {primᵖ x} ≼-⊥ = refl
⊔-≼ {primᵖ x} (≼-prim x₁) rewrite ∨-≤ _ _ x₁ = refl
⊔-≼ {ctorᵖ f x} ≼-⊥ = refl
⊔-≼ {ctorᵖ f x} (≼-ctor x₁) rewrite ≟-ctor-refl f = cong (ctorᵖ f) (⊔-≼-vec x₁)
⊔-≼ {x ？} ≼-⊥ = cong _？ (trans (⋎-comm ⊥ x) (⊥-⋎-ident x))
⊔-≼ {x ？} {ℓ} ≼-⊤ = cong _？ (⊤-absorbs-⋎ ℓ)
⊔-≼ {x ？} (≼-prim x₁) rewrite ∨-≤ _ _ x₁ = refl
⊔-≼ {x ？} (≼-ctor {f} x₁) rewrite ≟-ctor-refl f = cong _？ (cong (ctor f) (⋎-≼-vec x₁))

⊓-≼ {⊤ᵖ} ≼-⊤ = refl
⊓-≼ {⊥ᵖ} ≼₁ = refl
⊓-≼ {primᵖ x} ≼-⊤ = refl
⊓-≼ {primᵖ x} (≼-prim x₁) rewrite ∧-≤ _ _ x₁ = refl
⊓-≼ {ctorᵖ f x} ≼-⊤ = refl
⊓-≼ {ctorᵖ f x} (≼-ctor x₁) rewrite ≟-ctor-refl f = cong (ctorᵖ f) (⊓-≼-vec x₁)
⊓-≼ {x ？} (≼-⊥ {ℓ}) = cong _？ (⊥-absorbs-⋏ ℓ)
⊓-≼ {x ？} ≼-⊤ = refl
⊓-≼ {x ？} (≼-prim x₁) rewrite ∧-≤ _ _ x₁ = refl
⊓-≼ {x ？} (≼-ctor {f} x₁) rewrite ≟-ctor-refl f = cong _？ (cong (ctor f) (⋏-≼-vec x₁))



-- ⊔-assoc ⊤ᵖ p₂ p₃ = trans (cong (_⊔ p₃) (⌊⌋-⊤-⊔ p₂)) (⊤-⊔-⊔ ⌊ p₂ ⌋ p₃)
-- ⊔-assoc ⊥ᵖ ⊤ᵖ p₃ = sym (⊥-⊔-ident-l (⊤ ⊔ p₃))
-- ⊔-assoc ⊥ᵖ ⊥ᵖ p₃ = sym (⊥-⊔-ident-l (⊥ ⊔ p₃))
-- ⊔-assoc ⊥ᵖ (primᵖ x) p₃ = sym (⊥-⊔-ident-l (prim x ⊔ p₃))
-- ⊔-assoc ⊥ᵖ (ctorᵖ f x) p₃ = sym (⊥-⊔-ident-l (ctor f ⌊ x ⌋-vec ⊔ p₃))
-- ⊔-assoc ⊥ᵖ (x ？) p₃ = trans (cong (_⊔ p₃) (trans (⋎-comm ⊥ x) (⊥-⋎-ident x))) (sym (⊥-⊔-ident-l (x ⊔ p₃)))
-- ⊔-assoc (primᵖ x) ⊤ᵖ p₃ = ⊔-⊤-⊔ (prim x) p₃
-- ⊔-assoc (primᵖ x) ⊥ᵖ p₃ = cong (prim x ⊔_) (sym (⊥-⊔-ident-l p₃))
-- ⊔-assoc (primᵖ x) (primᵖ y) p₃ = {!   !}
-- ⊔-assoc (primᵖ x) (ctorᵖ f x₁) p₃ = {!   !}
-- ⊔-assoc (primᵖ x) (x₁ ？) p₃ = {!   !}
-- -- ⊔-assoc (primᵖ x) ⊤ᵖ p₃ = ⊔-⊤-⊔ (prim x) p₃
-- -- ⊔-assoc (primᵖ x) ⊥ᵖ p₃ = cong (prim x ⊔_) (sym (⊥-⊔-ident-l p₃))
-- -- ⊔-assoc (primᵖ x) (primᵖ x₁) ⊤ᵖ = refl
-- -- ⊔-assoc (primᵖ x) (primᵖ x₁) ⊥ᵖ = {!    !}
-- -- ⊔-assoc (primᵖ x) (primᵖ x₁) (primᵖ x₂) = {!   !}
-- -- ⊔-assoc (primᵖ x) (primᵖ x₁) (ctorᵖ f x₂) = {!   !}
-- -- ⊔-assoc (primᵖ x) (primᵖ x₁) (x₂ ？) = {!   !}
-- -- ⊔-assoc (primᵖ x) (ctorᵖ f x₁) p₃ = {!   !}
-- -- ⊔-assoc (primᵖ x) (x₁ ？) p₃ = {!   !}
-- ⊔-assoc (ctorᵖ f x) p₂ p₃ = {!   !}
-- ⊔-assoc (ℓ ？) p₂ p₃ = {!   !}


-- ⊓-assoc {⊤ᵖ} {p₂} {p₃} = refl
-- ⊓-assoc {⊥ᵖ} {p₂} {p₃} = trans (cong (_⊓ p₃) (⊥-absorbs-⊓ p₂)) (trans (⊥-absorbs-⊓ p₃) (sym (⊥-absorbs-⊓ (p₂ ⊓ p₃))))
-- ⊓-assoc {primᵖ x} {⊤ᵖ} {p₃} = refl
-- ⊓-assoc {primᵖ x} {⊥ᵖ} {p₃} = trans (⊥-absorbs-⊓ p₃) (sym (cong (primᵖ x ⊓_) (⊥-absorbs-⊓ p₃)))
-- ⊓-assoc {primᵖ x} {primᵖ y} {⊤ᵖ} = ⊤-⊓-ident _
-- ⊓-assoc {primᵖ x} {primᵖ y} {⊥ᵖ} = ⊥-absorbs-⊓-1 (primᵖ x ⊓ primᵖ y)
-- ⊓-assoc {primᵖ x} {primᵖ y} {primᵖ z} with x ∧ y | y ∧ z | inspect (x ∧_) y | inspect (y ∧_) z 
-- ⊓-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | just u | [ eq₁ ] | [ eq₂ ]
--   with w ∧ z | x ∧ u | inspect (w ∧_) z | inspect (x ∧_) u
-- ... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong primᵖ (∧-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
-- ⊓-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | just w | [ eq₁ ] | [ eq₂ ]
--   with x ∧ w | inspect (x ∧_) w
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊓-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | nothing | [ eq₁ ] | [ eq₂ ]
--   with w ∧ z | inspect (w ∧_) z
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊓-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
-- ⊓-assoc {primᵖ x} {primᵖ y} {ctorᵖ f x₁} with x ∧ y
-- ... | just w = refl
-- ... | nothing = refl
-- ⊓-assoc {primᵖ x} {primᵖ y} {x₁ ？} = {!   !}
-- ⊓-assoc {primᵖ x} {ctorᵖ f x₁} {p₃} = {!   !}
-- ⊓-assoc {primᵖ x} {x₁ ？} {p₃} = {!   !}
-- ⊓-assoc {ctorᵖ f x} {p₂} {p₃} = {!   !}
-- ⊓-assoc {x ？} {p₂} {p₃} = {!   !}

-- ⊔ʳ-assoc : ∀ {r₁ r₂ r₃} → (r₁ ⊔ʳ r₂) ⊔ʳ r₃ ≡ r₁ ⊔ʳ (r₂ ⊔ʳ r₃)
-- ⊓ʳ-assoc : ∀ {r₁ r₂ r₃} → (r₁ ⊓ʳ r₂) ⊓ʳ r₃ ≡ r₁ ⊓ʳ (r₂ ⊓ʳ r₃)

-- ⊔ʳ-assoc {⊤ᵖ} {r₂} {r₃} = refl -- ⊤-absorbs-⊔ʳ (r₂ ⊔ʳ r₃)
-- ⊔ʳ-assoc {⊥ᵖ} {r₂} {r₃} = trans (cong (_⊔ʳ r₃) (⊥-⊔ʳ-ident r₂)) (sym (⊥-⊔ʳ-ident (r₂ ⊔ʳ r₃))) -- (cong (⊥ᵖ ⊔ʳ_) (sym (⊥-⊔ʳ-ident r₂)))
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} with x ∨ y | y ∨ z | inspect (x ∨_) y | inspect (y ∨_) z 
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | just u | [ eq₁ ] | [ eq₂ ]
--   with w ∨ z | x ∨ u | inspect (w ∨_) z | inspect (x ∨_) u
-- ... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong primᵖ (∨-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | just w | [ eq₁ ] | [ eq₂ ]
--   with x ∨ w | inspect (x ∨_) w
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | nothing | [ eq₁ ] | [ eq₂ ]
--   with w ∨ z | inspect (w ∨_) z
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
-- ⊔ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} with f ≟-ctor g
-- ⊔ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} | no ne
--   with g ≟-ctor h
-- ... | no _ = refl
-- ... | yes refl
--   with f ≟-ctor g
-- ... | yes refl = ⊥-elim (ne refl)
-- ... | no _ = refl
-- ⊔ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} | yes refl
--   with g ≟-ctor h
-- ... | no _ = refl
-- ... | yes refl
--   with f ≟-ctor g
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   = cong (ctorᵖ f) (⊔ʳ-vec-assoc (variance f) xs ys zs)
--   where
--     ⊔ʳ-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec PartialElement n)
--                  → ⊔-vec vars (⊔-vec vars xs ys) zs ≡ ⊔-vec vars xs (⊔-vec vars ys zs)
--     ⊔ʳ-vec-assoc [] [] [] [] = refl
--     ⊔ʳ-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
--       cong₂ _∷_ (⊔-assoc {x} {y} {z}) (⊔ʳ-vec-assoc vars xs ys zs)
--     ⊔ʳ-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
--       cong₂ _∷_ (⊓-assoc {x} {y} {z}) (⊔ʳ-vec-assoc vars xs ys zs)
-- ⊔ʳ-assoc {primᵖ x} {⊤ᵖ} {r₃} = refl
-- ⊔ʳ-assoc {primᵖ x} {⊥ᵖ} {r₃} = cong (primᵖ x ⊔ʳ_) (sym (⊥-⊔ʳ-ident r₃))
-- ⊔ʳ-assoc {primᵖ x} {primᵖ x₁} {⊤ᵖ} = ⊤-absorbs-⊔ʳ (primᵖ x ⊔ʳ primᵖ x₁)
-- ⊔ʳ-assoc {primᵖ x} {primᵖ x₁} {⊥ᵖ} = ⊥-⊔ʳ-ident-1 (primᵖ x ⊔ʳ primᵖ x₁)
-- ⊔ʳ-assoc {primᵖ x} {primᵖ y} {ctorᵖ f x₂} with x ∨ y
-- ... | just w = refl
-- ... | nothing = refl
-- ⊔ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {⊤ᵖ} = refl
-- ⊔ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {⊥ᵖ} = refl
-- ⊔ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {primᵖ x₂} = refl
-- ⊔ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {ctorᵖ g x₂}
--   with f ≟-ctor g
-- ... | yes refl = refl
-- ... | no _ = refl
-- ⊔ʳ-assoc {ctorᵖ f x} {⊤ᵖ} {r₃} = refl
-- ⊔ʳ-assoc {ctorᵖ f x} {⊥ᵖ} {r₃} = cong (ctorᵖ f x ⊔ʳ_) (sym (⊥-⊔ʳ-ident r₃))
-- ⊔ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {⊤ᵖ} = refl
-- ⊔ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {⊥ᵖ} = refl
-- ⊔ʳ-assoc {ctorᵖ f _} {primᵖ x} {primᵖ y} with x ∨ y
-- ... | just w = refl
-- ... | nothing = refl
-- ⊔ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {ctorᵖ f₁ x₂} = refl
-- ⊔ʳ-assoc {ctorᵖ f x} {ctorᵖ f₁ x₁} {⊤ᵖ} = ⊤-absorbs-⊔ʳ (ctorᵖ f x ⊔ʳ ctorᵖ f₁ x₁)
-- ⊔ʳ-assoc {ctorᵖ f x} {ctorᵖ f₁ x₁} {⊥ᵖ} = ⊥-⊔ʳ-ident-1 (ctorᵖ f x ⊔ʳ ctorᵖ f₁ x₁)
-- ⊔ʳ-assoc {ctorᵖ f x} {ctorᵖ g x₁} {primᵖ x₂}
--   with f ≟-ctor g
-- ... | yes refl = refl
-- ... | no _ = refl

-- ⊓ʳ-assoc {⊤ᵖ} {r₂} {r₃} = refl
-- ⊓ʳ-assoc {⊥ᵖ} {r₂} {r₃} = trans (trans (cong (_⊓ʳ r₃) (⊥-absorbs-⊓ʳ r₂)) (⊥-absorbs-⊓ʳ r₃)) (sym (⊥-absorbs-⊓ʳ (r₂ ⊓ʳ r₃)))
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} with x ∧ y | y ∧ z | inspect (x ∧_) y | inspect (y ∧_) z 
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | just u | [ eq₁ ] | [ eq₂ ]
--   with w ∧ z | x ∧ u | inspect (w ∧_) z | inspect (x ∧_) u
-- ... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong primᵖ (∧-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
-- ... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | just w | [ eq₁ ] | [ eq₂ ]
--   with x ∧ w | inspect (x ∧_) w
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | just w | nothing | [ eq₁ ] | [ eq₂ ]
--   with w ∧ z | inspect (w ∧_) z
-- ... | nothing | [ eq₃ ] = refl
-- ... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {primᵖ z} | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
-- ⊓ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} with f ≟-ctor g
-- ⊓ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} | no ne
--   with g ≟-ctor h
-- ... | no _ = refl
-- ... | yes refl
--   with f ≟-ctor g
-- ... | yes refl = ⊥-elim (ne refl)
-- ... | no _ = refl
-- ⊓ʳ-assoc {ctorᵖ f xs} {ctorᵖ g ys} {ctorᵖ h zs} | yes refl
--   with g ≟-ctor h
-- ... | no _ = refl
-- ... | yes refl
--   with f ≟-ctor g
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   = cong (ctorᵖ f) (⊓ʳ-vec-assoc (variance f) xs ys zs)
--   where
--     ⊓ʳ-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec PartialElement n)
--                  → ⊓-vec vars (⊓-vec vars xs ys) zs ≡ ⊓-vec vars xs (⊓-vec vars ys zs)
--     ⊓ʳ-vec-assoc [] [] [] [] = refl
--     ⊓ʳ-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
--       cong₂ _∷_ (⊓-assoc {x} {y} {z}) (⊓ʳ-vec-assoc vars xs ys zs)
--     ⊓ʳ-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) = 
--       cong₂ _∷_ (⊔-assoc {x} {y} {z}) (⊓ʳ-vec-assoc vars xs ys zs)
-- ⊓ʳ-assoc {primᵖ x} {⊤ᵖ} {r₃} = refl
-- ⊓ʳ-assoc {primᵖ x} {⊥ᵖ} {r₃} = trans (⊥-absorbs-⊓ʳ r₃) (sym (cong (primᵖ x ⊓ʳ_) (⊥-absorbs-⊓ʳ r₃)))
-- ⊓ʳ-assoc {primᵖ x} {primᵖ x₁} {⊤ᵖ} = ⊤-⊓ʳ-ident (primᵖ x ⊓ʳ primᵖ x₁)
-- ⊓ʳ-assoc {primᵖ x} {primᵖ x₁} {⊥ᵖ} = ⊥-absorbs-⊓ʳ-1 (primᵖ x ⊓ʳ primᵖ x₁)
-- ⊓ʳ-assoc {primᵖ x} {primᵖ y} {ctorᵖ f x₂} with x ∧ y
-- ... | just w = refl
-- ... | nothing = refl
-- ⊓ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {⊤ᵖ} = ⊤-⊓ʳ-ident (primᵖ x ⊓ʳ ctorᵖ f x₁)
-- ⊓ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {⊥ᵖ} = ⊥-absorbs-⊓ʳ-1 (primᵖ x ⊓ʳ ctorᵖ f x₁)
-- ⊓ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {primᵖ x₂} = refl
-- ⊓ʳ-assoc {primᵖ x} {ctorᵖ f x₁} {ctorᵖ g x₂}
--   with f ≟-ctor g
-- ... | yes refl = refl
-- ... | no _ = refl
-- ⊓ʳ-assoc {ctorᵖ f x} {⊤ᵖ} {r₃} = refl
-- ⊓ʳ-assoc {ctorᵖ f x} {⊥ᵖ} {r₃} = trans (⊥-absorbs-⊓ʳ r₃) (sym (cong (ctorᵖ f x ⊓ʳ_) (⊥-absorbs-⊓ʳ r₃)))
-- ⊓ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {⊤ᵖ} = ⊤-⊓ʳ-ident (ctorᵖ f x ⊓ʳ primᵖ x₁)
-- ⊓ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {⊥ᵖ} = ⊥-absorbs-⊓ʳ-1 (ctorᵖ f x ⊓ʳ primᵖ x₁)
-- ⊓ʳ-assoc {ctorᵖ f _} {primᵖ x} {primᵖ y} with x ∧ y
-- ... | just w = refl
-- ... | nothing = refl
-- ⊓ʳ-assoc {ctorᵖ f x} {primᵖ x₁} {ctorᵖ f₁ x₂} = refl
-- ⊓ʳ-assoc {ctorᵖ f x} {ctorᵖ f₁ x₁} {⊤ᵖ} = ⊤-⊓ʳ-ident (ctorᵖ f x ⊓ʳ ctorᵖ f₁ x₁)
-- ⊓ʳ-assoc {ctorᵖ f x} {ctorᵖ f₁ x₁} {⊥ᵖ} = ⊥-absorbs-⊓ʳ-1 (ctorᵖ f x ⊓ʳ ctorᵖ f₁ x₁)
-- ⊓ʳ-assoc {ctorᵖ f x} {ctorᵖ g x₁} {primᵖ x₂}
--   with f ≟-ctor g
-- ... | yes refl = refl
-- ... | no _ = refl

-- ⊔-assoc {r₁ ？} {r₂ ？} {r₃ ？} = cong _？ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ？} {r₂ ？} {r₃ ！} = cong _！ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ？} {r₂ ！} {r₃ ？} = cong _？ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ？} {r₂ ！} {r₃ ！} = cong _！ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ！} {r₂ ？} {r₃ ？} = cong _？ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ！} {r₂ ？} {r₃ ！} = cong _！ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ！} {r₂ ！} {r₃ ？} = cong _？ (⊔ʳ-assoc {r₁} {r₂} {r₃})
-- ⊔-assoc {r₁ ！} {r₂ ！} {r₃ ！} = cong _！ (⊔ʳ-assoc {r₁} {r₂} {r₃})

-- ⊓-assoc {r₁ ？} {r₂ ？} {r₃ ？} = cong _？ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ？} {r₂ ？} {r₃ ！} = cong _！ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ？} {r₂ ！} {r₃ ？} = cong _？ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ？} {r₂ ！} {r₃ ！} = cong _！ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ！} {r₂ ？} {r₃ ？} = cong _？ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ！} {r₂ ？} {r₃ ！} = cong _！ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ！} {r₂ ！} {r₃ ？} = cong _？ (⊓ʳ-assoc {r₁} {r₂} {r₃})
-- ⊓-assoc {r₁ ！} {r₂ ！} {r₃ ！} = cong _！ (⊓ʳ-assoc {r₁} {r₂} {r₃})


-- ⌊⌋-⊔ (r₁ ？) (r₂ ？) = ⌊⌋-⊔ʳ r₁ r₂
-- ⌊⌋-⊔ (r₁ ？) (r₂ ！) = ⌊⌋-⊔ʳ r₁ r₂
-- ⌊⌋-⊔ (r₁ ！) (r₂ ？) = ⌊⌋-⊔ʳ r₁ r₂ 
-- ⌊⌋-⊔ (r₁ ！) (r₂ ！) = ⌊⌋-⊔ʳ r₁ r₂

-- ⌊⌋-⊓ (r₁ ？) (r₂ ？) = ⌊⌋-⊓ʳ r₁ r₂
-- ⌊⌋-⊓ (r₁ ？) (r₂ ！) = ⌊⌋-⊓ʳ r₁ r₂
-- ⌊⌋-⊓ (r₁ ！) (r₂ ？) = ⌊⌋-⊓ʳ r₁ r₂
-- ⌊⌋-⊓ (r₁ ！) (r₂ ！) = ⌊⌋-⊓ʳ r₁ r₂

-- ⌊⌋-⊔ ⊤ᵖ p₂ = refl
-- ⌊⌋-⊔ ⊥ᵖ p₂ = trans (cong ⌊_⌋ (⊥-⊔-ident p₂)) (sym (trans (⋎-comm ⊥ ⌊ p₂ ⌋) (⊥-⋎-ident ⌊ p₂ ⌋)))
-- ⌊⌋-⊔ (primᵖ x) ⊤ᵖ = refl
-- ⌊⌋-⊔ (primᵖ x) ⊥ᵖ = refl
-- ⌊⌋-⊔ (primᵖ x) (primᵖ y) with x ∨ y
-- ... | just _ = refl
-- ... | nothing = refl
-- ⌊⌋-⊔ (primᵖ x) (ctorᵖ f x₁) = refl
-- ⌊⌋-⊔ (ctorᵖ f x) ⊤ᵖ = refl
-- ⌊⌋-⊔ (ctorᵖ f x) ⊥ᵖ = refl
-- ⌊⌋-⊔ (ctorᵖ f x) (primᵖ x₁) = refl
-- ⌊⌋-⊔ (ctorᵖ f xs) (ctorᵖ g ys) with f ≟-ctor g
-- ... | no _ = refl
-- ... | yes refl = cong (ctor f) (⌊⌋-⊔-vec (variance f) xs ys)
-- ⌊⌋-⊔ (p₁ ？) ⊤ᵖ = sym (⊤-absorbs-⋎ ⌊ p₁ ⌋)
-- ⌊⌋-⊔ (p₁ ？) ⊥ᵖ = sym (⊥-⋎-ident ⌊ p₁ ⌋)
-- ⌊⌋-⊔ (p₁ ？) p₂@(primᵖ x) = ⌊⌋-⊔ p₁ p₂
-- ⌊⌋-⊔ (p₁ ？) p₂@(ctorᵖ f x) = ⌊⌋-⊔ p₁ p₂
-- ⌊⌋-⊔ p₁@(primᵖ _) (p₂ ？) = ⌊⌋-⊔ p₁ p₂
-- ⌊⌋-⊔ p₁@(ctorᵖ _ _) (p₂ ？) = ⌊⌋-⊔ p₁ p₂
-- ⌊⌋-⊔ p₁@(_ ？) (p₂ ？) = ⌊⌋-⊔ p₁ p₂

-- ⌊⌋-⊓ ⊤ᵖ p₂ = refl
-- ⌊⌋-⊓ ⊥ᵖ p₂ = trans (cong ⌊_⌋ (⊥-absorbs-⊓ p₂)) (sym (trans (⋏-comm ⊥ ⌊ p₂ ⌋) (⊥-absorbs-⋏ ⌊ p₂ ⌋)))
-- ⌊⌋-⊓ (primᵖ x) ⊤ᵖ = refl
-- ⌊⌋-⊓ (primᵖ x) ⊥ᵖ = refl
-- ⌊⌋-⊓ (primᵖ x) (primᵖ y) with x ∧ y
-- ... | just _ = refl
-- ... | nothing = refl
-- ⌊⌋-⊓ (primᵖ x) (ctorᵖ f x₁) = refl
-- ⌊⌋-⊓ (ctorᵖ f x) ⊤ᵖ = refl
-- ⌊⌋-⊓ (ctorᵖ f x) ⊥ᵖ = refl
-- ⌊⌋-⊓ (ctorᵖ f x) (primᵖ x₁) = refl
-- ⌊⌋-⊓ (ctorᵖ f xs) (ctorᵖ g ys) with f ≟-ctor g
-- ... | no _ = refl
-- ... | yes refl = cong (ctor f) (⌊⌋-⊓-vec (variance f) xs ys)
-- ⌊⌋-⊓ (p₁ ？) ⊤ᵖ = sym (⊤-⋏-ident ⌊ p₁ ⌋)
-- ⌊⌋-⊓ (p₁ ？) ⊥ᵖ = sym (⊥-absorbs-⋏ ⌊ p₁ ⌋)
-- ⌊⌋-⊓ (p₁ ？) (primᵖ x) = ⌊⌋-⊓ p₁ (primᵖ x)
-- ⌊⌋-⊓ (p₁ ？) (ctorᵖ f x) = ⌊⌋-⊓ p₁ (ctorᵖ f x)
-- ⌊⌋-⊓ p₁@(_ ？) (q₂ ？) = ⌊⌋-⊓ p₁ q₂
-- ⌊⌋-⊓ (primᵖ x) (q ？) = ⌊⌋-⊓ (primᵖ x) q
-- ⌊⌋-⊓ (ctorᵖ f xs) (q ？) = ⌊⌋-⊓ (ctorᵖ f xs) q

-- ⌊⌋-⊓ʳ ⊤ᵖ r₂ = refl
-- ⌊⌋-⊓ʳ ⊥ᵖ ⊤ᵖ = refl
-- ⌊⌋-⊓ʳ ⊥ᵖ ⊥ᵖ = refl
-- ⌊⌋-⊓ʳ ⊥ᵖ (primᵖ x) = refl
-- ⌊⌋-⊓ʳ ⊥ᵖ (ctorᵖ f x) = refl
-- ⌊⌋-⊓ʳ (primᵖ x) ⊤ᵖ = refl
-- ⌊⌋-⊓ʳ (primᵖ x) ⊥ᵖ = refl
-- ⌊⌋-⊓ʳ (primᵖ x) (primᵖ y) with x ∧ y
-- ... | just z = refl
-- ... | nothing = refl
-- ⌊⌋-⊓ʳ (primᵖ x) (ctorᵖ f x₁) = refl
-- ⌊⌋-⊓ʳ (ctorᵖ f x) ⊤ᵖ = refl
-- ⌊⌋-⊓ʳ (ctorᵖ f x) ⊥ᵖ = refl
-- ⌊⌋-⊓ʳ (ctorᵖ f x) (primᵖ x₁) = refl
-- ⌊⌋-⊓ʳ (ctorᵖ f xs) (ctorᵖ g ys) with f ≟-ctor g
-- ... | no _ = refl
-- ... | yes refl = cong (ctor f) (⌊⌋-⊓ʳ-vec (variance f) xs ys)


-- infix 5 _⨾_

-- _⨾_ : PPair → PPair → Maybe PPair
-- (r₁ , p₁) ⨾ (r₂ , p₂) with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
-- ... | no _ = nothing
-- ... | yes _ = just (r₂ ⊓ r₁ , p₁ ⊔ p₂)

-- infix 4 ⊢_⦂_
-- infix 4 ⊢ʳ_⦂_

-- data ⊢_⦂_ : PartialElement → OpenElement → Set

-- data ⊢ʳ_⦂_ : RawElement → OpenElement → Set where
--   ⊢⊤ : ⊢ʳ ⊤ᵖ ⦂ ⊤ᵒ
--   ⊢⊥ : ⊢ʳ ⊥ᵖ ⦂ ⊥ᵒ
--   ⊢prim : ∀ {x} → ⊢ʳ primᵖ x ⦂ primᵒ x
--   ⊢ctor
--     : ∀ {f : Constructor} {ps : Vec PartialElement (arity f)} {es : Vec OpenElement (arity f)}
--     → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps es)
--     -----------------------------------------------
--     → ⊢ʳ ctorᵖ f ps ⦂ ctorᵒ f es

-- data ⊢_⦂_ where
--   ⊢!
--     : ∀ {r o}
--     → ⊢ʳ r ⦂ o
--     ----------------------
--     → ⊢ r ！ ⦂ o
--   ⊢?
--     : ∀ r
--     ----------------------
--     → ⊢ r ？ ⦂ ⋆


-- data Coercion : Set where
--   ⟨_⇒_⟩ : OpenElement → OpenElement → Coercion

-- infix 4 ⊢ᴾ_⦂_

-- data ⊢ᴾ_⦂_ : PPair → Coercion → Set where
--   ⊢Pc
--     : ∀ {p̂ p o₁ o₂}
--     → ⊢ p̂ ⦂ o₁
--     → ⊢ p ⦂ o₂
--     → ⌊ p̂ ⌋ ≼ ⌊ p ⌋
--     -----------------------------
--     → ⊢ᴾ (p̂ , p) ⦂ ⟨ o₁ ⇒ o₂ ⟩
--   ⊢P?
--     -----------------------------
--     : ⊢ᴾ (⊤ᵖ ？ , ⊥ᵖ ？) ⦂ ⟨ ⋆ ⇒ ⋆ ⟩

-- relation-pres
--   : ∀ {p̂₁ p₁ p̂₂ p₂ p̂ p}
--   → (p̂₁ , p₁) ⨾ (p̂₂ , p₂) ≡ just (p̂ , p)
--   -------------------------------------------------------------------
--   → ⌊ p̂ ⌋ ≼ ⌊ p̂₁ ⌋ × ⌊ p̂ ⌋ ≼ ⌊ p̂₂ ⌋ × ⌊ p₁ ⌋ ≼ ⌊ p ⌋ × ⌊ p₂ ⌋ ≼ ⌊ p ⌋
-- relation-pres {p̂₁} {p₁} {p̂₂} {p₂} {p̂} {p} eq with ≼-dec ⌊ p₁ ⌋ ⌊ p̂₂ ⌋
-- relation-pres {p̂₁} {p₁} {p̂₂} {p₂} {p̂} {p} () | no _
-- relation-pres {p̂₁} {p₁} {p̂₂} {p₂} {p̂} {p} refl | yes _ rewrite ⌊⌋-⊓ p̂₂ p̂₁ | ⌊⌋-⊔ p₁ p₂
--   = ⋏-≼-right ⌊ p̂₂ ⌋ ⌊ p̂₁ ⌋ , ⋏-≼-left ⌊ p̂₂ ⌋ ⌊ p̂₁ ⌋ , ⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋ , ⋎-≼-right ⌊ p₁ ⌋ ⌊ p₂ ⌋
  

-- merge-lemma-1
--   : ∀ {p₁ p₂ g₁ g₂}
--   → ⊢ p₁ ⦂ g₁
--   → ⊢ p₂ ⦂ g₂
--   → ⌊ p₁ ⌋ ≼ ⌊ p₂ ⌋
--   ------------------------
--   → ⊢ p₁ ⊔ p₂ ⦂ g₂

-- merge-lemma-2
--   : ∀ {p̂₁ p̂₂ g₁ g₂}
--   → ⊢ p̂₁ ⦂ g₁
--   → ⊢ p̂₂ ⦂ g₂
--   → ⌊ p̂₁ ⌋ ≼ ⌊ p̂₂ ⌋
--   ------------------------
--   → ⊢ p̂₂ ⊓ p̂₁ ⦂ g₁

-- typing-raw-element : ∀ r → ∃[ o ] ⊢ʳ r ⦂ o

-- typing-partial-element : ∀ p → ∃[ o ] ⊢ p ⦂ o
-- typing-partial-element (x ？) = _ , ⊢? x
-- typing-partial-element (x ！) using _ , ⊢x ← typing-raw-element x = _ , ⊢! ⊢x

-- typing-vec : ∀ {n} (ps : Vec _ n) → ∃[ es ] All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps es)
-- typing-vec [] = [] , []All
-- typing-vec (p ∷ ps)
--   using _ , ⊢p ← typing-partial-element p
--   using _ , ⊢ps ← typing-vec ps
--   = _ , ⊢p ∷All ⊢ps

-- typing-raw-element ⊤ᵖ = _ , ⊢⊤
-- typing-raw-element ⊥ᵖ = _ , ⊢⊥
-- typing-raw-element (primᵖ x) = _ , ⊢prim
-- typing-raw-element (ctorᵖ f x) 
--   = let _ , x₁ = typing-vec x in _ , ⊢ctor x₁


-- merge-lemma-1-vec
--   : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ : Vec PartialElement n} {es₁ es₂ : Vec OpenElement n}
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₁ es₁)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₂ es₂)
--   → AllVariance vars (map ⌊_⌋ ps₁) (map ⌊_⌋ ps₂)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip (⊔-vec vars ps₁ ps₂) es₂)
-- merge-lemma-1-vec {vars = []} {[]} {[]} {[]} {[]} []All []All nil = []All
-- merge-lemma-1-vec {vars = Covariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p₁⦂e₁ ∷All all₁) (p₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-1 p₁⦂e₁ p₂⦂e₂ app ∷All merge-lemma-1-vec all₁ all₂ apps
-- merge-lemma-1-vec {vars = Contravariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p₁⦂e₁ ∷All all₁) (p₂⦂e₂ ∷All all₂) (cons app apps) 
--   = merge-lemma-2 p₂⦂e₂ p₁⦂e₁ app ∷All merge-lemma-1-vec all₁ all₂ apps

-- merge-lemma-2-vec
--   : ∀ {n} {vars : Vec Variance n} {p̂s₁ p̂s₂ : Vec PartialElement n} {es₁ es₂ : Vec OpenElement n}
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip p̂s₁ es₁)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip p̂s₂ es₂)
--   → AllVariance vars (map ⌊_⌋ p̂s₁) (map ⌊_⌋ p̂s₂)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip (⊓-vec vars p̂s₂ p̂s₁) es₁)
-- merge-lemma-2-vec {vars = []} {[]} {[]} {[]} {[]} []All []All nil = []All
-- merge-lemma-2-vec {vars = Covariant ∷ vars} {p̂₁ ∷ p̂s₁} {p̂₂ ∷ p̂s₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p̂₁⦂e₁ ∷All all₁) (p̂₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-2 p̂₁⦂e₁ p̂₂⦂e₂ app ∷All merge-lemma-2-vec all₁ all₂ apps
-- merge-lemma-2-vec {vars = Contravariant ∷ vars} {p̂₁ ∷ p̂s₁} {p̂₂ ∷ p̂s₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p̂₁⦂e₁ ∷All all₁) (p̂₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-1 p̂₂⦂e₂ p̂₁⦂e₁ app ∷All merge-lemma-2-vec all₁ all₂ apps

-- merge-lemma-1 (⊢! ⊢⊤) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! ⊢⊥) (⊢! {r} x₁) ≼₁ rewrite ⊥-⊔ʳ-ident r = ⊢! x₁
-- merge-lemma-1 (⊢! ⊢prim) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! ⊢prim) (⊢! ⊢prim) (≼-prim x)
--   rewrite ∨-≤ _ _ x
--   = ⊢! ⊢prim
-- merge-lemma-1 (⊢! (⊢ctor x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! (⊢ctor {f} {ps₁} {es₁} x)) (⊢! (⊢ctor {_} {ps₂} {es₂} x₁)) (≼-ctor x₂) 
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-1-vec x x₁ x₂))
-- merge-lemma-1 (⊢! x) (⊢? r) ≼₁ = ⊢? _
-- merge-lemma-1 (⊢? ⊤ᵖ) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? ⊥ᵖ) (⊢! {r} x) ≼₁ rewrite ⊥-⊔ʳ-ident r = ⊢! x
-- merge-lemma-1 (⊢? (primᵖ x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? (primᵖ x)) (⊢! ⊢prim) (≼-prim x₁)
--   rewrite ∨-≤ _ _ x₁
--   = ⊢! ⊢prim
-- merge-lemma-1 (⊢? (ctorᵖ f x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? (ctorᵖ f ps₁)) (⊢! (⊢ctor {_} {ps₂} {es₂} x₁)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl 
--   using _ , ⊢ps₁ ← typing-vec ps₁
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-1-vec ⊢ps₁ x₁ x₂))
-- merge-lemma-1 (⊢? r₁) (⊢? r₂) ≼₁ = ⊢? _

-- merge-lemma-2 (⊢! ⊢⊤) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-2 (⊢! ⊢⊥) (⊢! {r} x₁) ≼₁ rewrite ⊥-absorbs-⊓ʳ-1 r = ⊢! ⊢⊥
-- merge-lemma-2 (⊢! ⊢prim) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢prim
-- merge-lemma-2 (⊢! ⊢prim) (⊢! ⊢prim) (≼-prim ≤₁)
--   rewrite ∧-≤ _ _ ≤₁
--   = ⊢! ⊢prim
-- merge-lemma-2 (⊢! (⊢ctor x)) (⊢! ⊢⊤) ≼₁ = ⊢! (⊢ctor x)
-- merge-lemma-2 (⊢! (⊢ctor {f} {ps₁} x)) (⊢! (⊢ctor {f} {ps₂} x₁)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-2-vec x x₁ x₂))
-- merge-lemma-2 (⊢! ⊢⊤) (⊢? ⊤ᵖ) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-2 (⊢! ⊢⊥) (⊢? r) ≼₁ rewrite ⊥-absorbs-⊓ʳ-1 r = ⊢! ⊢⊥
-- merge-lemma-2 (⊢! ⊢prim) (⊢? ⊤ᵖ) ≼₁ = ⊢! ⊢prim
-- merge-lemma-2 (⊢! ⊢prim) (⊢? (primᵖ x)) (≼-prim ≤₁)
--   rewrite ∧-≤ _ _ ≤₁
--   = ⊢! ⊢prim
-- merge-lemma-2 (⊢! (⊢ctor x)) (⊢? ⊤ᵖ) ≼₁ = ⊢! (⊢ctor x)
-- merge-lemma-2 (⊢! (⊢ctor {f} {ps₁} x)) (⊢? (ctorᵖ f ps₂)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   using _ , ⊢ps₂ ← typing-vec ps₂
--   = ⊢! (⊢ctor (merge-lemma-2-vec x ⊢ps₂ x₂))
-- merge-lemma-2 (⊢? r) (⊢! x) ≼₁ = ⊢? _
-- merge-lemma-2 (⊢? r) (⊢? r₁) ≼₁ = ⊢? _

-- merge-mono
--   : ∀ {p̂₁ p₁ p̂₂ p₂ g₁ g₂ g₃}
--   → ⊢ p̂₁ ⦂ g₁
--   → ⊢ p̂₂ ⦂ g₂
--   → ⌊ p̂₁ ⌋ ≼ ⌊ p₁ ⌋
--   → ⊢ p₁ ⦂ g₂
--   → ⊢ p₂ ⦂ g₃
--   → ⌊ p̂₂ ⌋ ≼ ⌊ p₂ ⌋
--   → ⌊ p₁ ⌋ ≼ ⌊ p̂₂ ⌋
--   -------------------------------------------
--   → ⊢ᴾ p̂₂ ⊓ p̂₁ , p₁ ⊔ p₂ ⦂ ⟨ g₁ ⇒ g₃ ⟩
-- merge-mono {p̂₁} {p₁} {p̂₂} {p₂} ⊢p₁ ⊢p₂ ≼₁ ⊢p₃ ⊢p₄ ≼₂ ≼₃
--   = ⊢Pc (merge-lemma-2 ⊢p₁ ⊢p₂ (≼-trans ≼₁ ≼₃)) (merge-lemma-1 ⊢p₃ ⊢p₄ (≼-trans ≼₃ ≼₂)) k
--   where
--     k : ⌊ p̂₂ ⊓ p̂₁ ⌋ ≼ ⌊ p₁ ⊔ p₂ ⌋
--     k rewrite (⌊⌋-⊓ p̂₂ p̂₁) | (⌊⌋-⊔ p₁ p₂)
--       = ≼-trans (⋏-≼-right ⌊ p̂₂ ⌋ ⌊ p̂₁ ⌋) (≼-trans ≼₁ (⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋))

-- pres
--   : ∀ {P₁ P₂ P g₁ g₂ g₃}
--   → ⊢ᴾ P₁ ⦂ ⟨ g₁ ⇒ g₂ ⟩
--   → ⊢ᴾ P₂ ⦂ ⟨ g₂ ⇒ g₃ ⟩
--   → P₁ ⨾ P₂ ≡ just P
--   -------------------------------------------
--   → ⊢ᴾ P ⦂ ⟨ g₁ ⇒ g₃ ⟩

-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P₁ ⊢P₂ eq with ≼-dec ⌊ p₁ ⌋ ⌊ p̂₂ ⌋
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P₁ ⊢P₂ () | no _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc x x₁ x₂) (⊢Pc x₃ x₄ x₅) refl | yes ≼₁ = merge-mono x x₃ x₂ x₁ x₄ x₅ ≼₁
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? ⊢P? refl | yes _ = ⊢P?
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! x) (⊢? ⊤ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (⊤ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! x) (⊢? ⊥ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! x) (⊢? (primᵖ x₁)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (primᵖ x₁ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! x) (⊢? (ctorᵖ f x₁)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (ctorᵖ f x₁ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? ⊤ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (⊤ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? ⊥ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? (primᵖ x)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (primᵖ x ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? (ctorᵖ f x)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (ctorᵖ f x ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} ⊢prim) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! ⊢prim) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} (⊢ctor x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! (⊢ctor x)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {⊥ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {primᵖ x} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {ctorᵖ f x} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! {primᵖ x₃} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! {ctorᵖ f₁ x₃} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! ⊢⊤) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! ⊢⊥) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! ⊢prim) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢! (⊢ctor x)) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} (⊢Pc (⊢? ℓ) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! ⊢prim) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! ⊢prim) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x₁)) (⊢! (⊢ctor x)) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x₁ ⊓ʳ ⊤ᵖ)) (⊢! (⊢ctor x)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? ⊥ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? (primᵖ x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ primᵖ x)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? (ctorᵖ f x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ctorᵖ f x)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢? (primᵖ x₁)) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ primᵖ x₁)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {p̂₁ , p₁} {p̂₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢? (ctorᵖ f₁ x₁)) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ctorᵖ f₁ x₁)) x₂


-- _⨾⨾_ : Maybe PPair → Maybe PPair → Maybe PPair
-- nothing ⨾⨾ _ = nothing
-- _ ⨾⨾ nothing = nothing
-- just P₁ ⨾⨾ just P₂ = P₁ ⨾ P₂

-- ⨾⨾-nothing : ∀ P → P ⨾⨾ nothing ≡ nothing
-- ⨾⨾-nothing (just x) = refl
-- ⨾⨾-nothing nothing = refl

-- ⨾-com
--   : ∀ P₁ P₂ P₃
--   → (P₁ ⨾⨾ P₂) ⨾⨾ P₃ ≡ P₁ ⨾⨾ (P₂ ⨾⨾ P₃)
-- ⨾-com (just (p̂₁ , p₁)) (just (p̂₂ , p₂)) (just (p̂₃ , p₃)) with ≼-dec ⌊ p₁ ⌋ ⌊ p̂₂ ⌋ | ≼-dec ⌊ p₂ ⌋ ⌊ p̂₃ ⌋
-- ⨾-com (just (p̂₁ , p₁)) (just (p̂₂ , p₂)) (just (p̂₃ , p₃)) | yes ≼₁ | yes ≼₂
--   with ≼-dec ⌊ p₁ ⊔ p₂ ⌋ ⌊ p̂₃ ⌋ | ≼-dec ⌊ p₁ ⌋ ⌊ p̂₃ ⊓ p̂₂ ⌋
-- ... | yes ≼₃ | yes ≼₄ = cong just (cong₂ _,_ (sym (⊓-assoc {p̂₃} {p̂₂} {p̂₁})) (⊔-assoc {p₁} {p₂} {p₃}))
-- ... | yes ≼₃ | no ⋠₄
--   rewrite ⌊⌋-⊔ p₁ p₂ | ⌊⌋-⊓ p̂₃ p̂₂
--   = ⊥-elim (⋠₄ (⋏-greatest-lower-bound (≼-trans (⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋) ≼₃) ≼₁))
-- ... | no ⋠₃ | yes ≼₄
--   rewrite ⌊⌋-⊔ p₁ p₂ | ⌊⌋-⊓ p̂₃ p̂₂
--   = ⊥-elim (⋠₃ (⋎-least-upper-bound (≼-trans ≼₄ (⋏-≼-left ⌊ p̂₃ ⌋ ⌊ p̂₂ ⌋)) ≼₂))
-- ... | no ⋠₃ | no ⋠₄ = refl
-- ⨾-com (just (p̂₁ , p₁)) (just (p̂₂ , p₂)) (just (p̂₃ , p₃)) | yes ≼₁ | no ⋠₂
--   with ≼-dec ⌊ p₁ ⊔ p₂ ⌋ ⌊ p̂₃ ⌋
-- ... | yes ≼₃ rewrite ⌊⌋-⊔ p₁ p₂ = ⊥-elim (⋠₂ (≼-trans (⋎-≼-right ⌊ p₁ ⌋ ⌊ p₂ ⌋) ≼₃))
-- ... | no _ = refl
-- ⨾-com (just (p̂₁ , p₁)) (just (p̂₂ , p₂)) (just (p̂₃ , p₃)) | no ⋠₁ | yes ≼₂
--   with ≼-dec ⌊ p₁ ⌋ ⌊ p̂₃ ⊓ p̂₂ ⌋
-- ... | yes ≼₃ rewrite ⌊⌋-⊓ p̂₃ p̂₂ = ⊥-elim (⋠₁ (≼-trans ≼₃ (⋏-≼-right ⌊ p̂₃ ⌋ ⌊ p̂₂ ⌋)))
-- ... | no _ = refl
-- ⨾-com (just (p̂₁ , p₁)) (just (p̂₂ , p₂)) (just (p̂₃ , p₃)) | no _ | no _ = refl
-- ⨾-com (just P₁) (just P₂) nothing = ⨾⨾-nothing (P₁ ⨾ P₂)
-- ⨾-com (just x) nothing P₃ = refl
-- ⨾-com nothing P₂ P₃ = refl
