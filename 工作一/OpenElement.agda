open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; updateAt; _[_]≔_; _[_]=_)
open import Data.Vec.Relation.Unary.All using (All)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic renaming (⊤ to True)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; inspect; [_])


open import Depends

module OpenElement {{ 𝓓 : Depends }} where


data OpenElement : Set where
  ⋆ : OpenElement
  ⊤ᵒ : OpenElement
  ⊥ᵒ : OpenElement
  primᵒ : Carrier → OpenElement
  ctorᵒ : (f : Constructor) → Vec OpenElement (arity f) → OpenElement

data _<∶_ : OpenElement → OpenElement → Set
data AllVariance<∶ : {n : ℕ} → (vars : Vec Variance n) (as bs : Vec OpenElement n) → Set
ApplyVariance<∶ : Variance → OpenElement → OpenElement → Set

ApplyVariance<∶ Covariant     A B = A <∶ B
ApplyVariance<∶ Contravariant A B = B <∶ A

data _<∶_ where
  <∶-⊥ : ∀ {o} → ⊥ᵒ <∶ o
  <∶-⊤ : ∀ {o} → o <∶ ⊤ᵒ
  <∶-prim : ∀ {x y} → x ≤ y → primᵒ x <∶ primᵒ y
  <∶-ctor : ∀ {f} {xs ys : Vec OpenElement (arity f)} → AllVariance<∶ (variance f) xs ys → ctorᵒ f xs <∶ ctorᵒ f ys
  <∶-⋆ : ⋆ <∶ ⋆

data AllVariance<∶ where
  nil  : AllVariance<∶ [] [] []
  cons : ∀ {n} {var : Variance} {vars' : Vec Variance n} {a b : OpenElement} {as' bs' : Vec OpenElement n} →
         ApplyVariance<∶ var a b →
         AllVariance<∶ vars' as' bs' →
         AllVariance<∶ (var ∷ vars') (a ∷ as') (b ∷ bs')


data _≾_ : OpenElement → OpenElement → Set
data AllVariance≾ : {n : ℕ} → (vars : Vec Variance n) (as bs : Vec OpenElement n) → Set
ApplyVariance≾ : Variance → OpenElement → OpenElement → Set

ApplyVariance≾ Covariant     A B = A ≾ B
ApplyVariance≾ Contravariant A B = B ≾ A

data _≾_ where
  ≾-⊥ : ∀ {o} → ⊥ᵒ ≾ o
  ≾-⊤ : ∀ {o} → o ≾ ⊤ᵒ
  ≾-prim : ∀ {x y} → x ≤ y → primᵒ x ≾ primᵒ y
  ≾-ctor : ∀ {f} {xs ys : Vec OpenElement (arity f)} → AllVariance≾ (variance f) xs ys → ctorᵒ f xs ≾ ctorᵒ f ys
  ≾-⋆-l : ∀ {o} → ⋆ ≾ o
  ≾-⋆-r : ∀ {o} → o ≾ ⋆

data AllVariance≾ where
  nil  : AllVariance≾ [] [] []
  cons : ∀ {n} {var : Variance} {vars' : Vec Variance n} {a b : OpenElement} {as' bs' : Vec OpenElement n} →
         ApplyVariance≾ var a b →
         AllVariance≾ vars' as' bs' →
         AllVariance≾ (var ∷ vars') (a ∷ as') (b ∷ bs')
