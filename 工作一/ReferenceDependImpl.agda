open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥)
open import Data.Maybe
open import Data.Unit using (tt) renaming (⊤ to True)
open import Data.Vec
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; refl)
open import Function using (case_of_)
import Level

open import Depends

module ReferenceDependImpl where

data ReferenceCtor : Set where
  Func : ReferenceCtor -- a -> b
  Ref : ReferenceCtor -- Ref (a, b)

data ReferencePrim : Set where
  Int : ReferencePrim
  Float : ReferencePrim
  Unit : ReferencePrim

data ReferenceKind : Set where
  kind-type : ReferenceKind

_∨-reference_ : ReferencePrim → ReferencePrim → Maybe ReferencePrim
Int ∨-reference Int = just Int
Int ∨-reference Float = just Float
Float ∨-reference Int = just Float
Float ∨-reference Float = just Float
Unit ∨-reference Unit = just Unit
_ ∨-reference _ = nothing

_∧-reference_ : ReferencePrim → ReferencePrim → Maybe ReferencePrim
Int ∧-reference Int = just Int
Int ∧-reference Float = just Int
Float ∧-reference Int = just Int
Float ∧-reference Float = just Float
Unit ∧-reference Unit = just Unit
_ ∧-reference _ = nothing


-- 偏序关系：Int ≤ Float
data _≤-reference_ : ReferencePrim → ReferencePrim → Set where
  ≤-Int-Int : Int ≤-reference Int
  ≤-Int-Float : Int ≤-reference Float
  ≤-Float-Float : Float ≤-reference Float
  ≤-Unit-Unit : Unit ≤-reference Unit

≤-reference-refl : ∀ {x} → x ≤-reference x
≤-reference-refl {Int} = ≤-Int-Int
≤-reference-refl {Float} = ≤-Float-Float
≤-reference-refl {Unit} = ≤-Unit-Unit

≤-reference-trans : ∀ {x y z} → x ≤-reference y → y ≤-reference z → x ≤-reference z
≤-reference-trans ≤-Int-Int ≤-Int-Int = ≤-Int-Int
≤-reference-trans ≤-Int-Int ≤-Int-Float = ≤-Int-Float
≤-reference-trans ≤-Int-Float ≤-Float-Float = ≤-Int-Float
≤-reference-trans ≤-Float-Float ≤-Float-Float = ≤-Float-Float
≤-reference-trans ≤-Unit-Unit ≤-Unit-Unit = ≤-Unit-Unit

≤-reference-antisym : ∀ {x y} → x ≤-reference y → y ≤-reference x → x ≡ y
≤-reference-antisym ≤-Int-Int ≤-Int-Int = refl
≤-reference-antisym ≤-Int-Float ()
≤-reference-antisym ≤-Float-Float ≤-Float-Float = refl
≤-reference-antisym ≤-Unit-Unit ≤-Unit-Unit = refl

reference-kinding : ReferencePrim → ReferenceKind
reference-kinding _ = kind-type

reference-arity : ReferenceCtor → ℕ
reference-arity Func = 2
reference-arity Ref = 2

reference-variance : (f : ReferenceCtor) → Vec Variance (reference-arity f)
reference-variance Func = Contravariant ∷ Covariant ∷ []
reference-variance Ref = Contravariant ∷ Covariant ∷ []

reference-kinding-ctor : (f : ReferenceCtor) → Vec ReferenceKind (reference-arity f) × ReferenceKind
reference-kinding-ctor Func = kind-type ∷ kind-type ∷ [] , kind-type
reference-kinding-ctor Ref = kind-type ∷ kind-type ∷ [] , kind-type

_≟-reference_ : (x y : ReferencePrim) → Dec (x ≡ y)
Int ≟-reference Int = yes refl
Int ≟-reference Float = no λ()
Int ≟-reference Unit = no λ()
Float ≟-reference Int = no λ()
Float ≟-reference Float = yes refl
Float ≟-reference Unit = no λ()
Unit ≟-reference Int = no λ()
Unit ≟-reference Float = no λ()
Unit ≟-reference Unit = yes refl

_≟-reference-ctor_ : (f₁ f₂ : ReferenceCtor) → Dec (f₁ ≡ f₂)
Func ≟-reference-ctor Func = yes refl
Func ≟-reference-ctor Ref = no λ()
Ref ≟-reference-ctor Func = no λ()
Ref ≟-reference-ctor Ref = yes refl

_≟-reference-kind_ : (k₁ k₂ : ReferenceKind) → Dec (k₁ ≡ k₂)
kind-type ≟-reference-kind kind-type = yes refl

_≤?-reference_ : (x y : ReferencePrim) → Dec (x ≤-reference y)
Int ≤?-reference Int = yes ≤-Int-Int
Int ≤?-reference Float = yes ≤-Int-Float
Int ≤?-reference Unit = no λ()
Float ≤?-reference Int = no λ()
Float ≤?-reference Float = yes ≤-Float-Float
Float ≤?-reference Unit = no λ()
Unit ≤?-reference Int = no λ()
Unit ≤?-reference Float = no λ()
Unit ≤?-reference Unit = yes ≤-Unit-Unit

∨-reference-upper-bound : ∀ x y z → x ∨-reference y ≡ just z → (x ≤-reference z) × (y ≤-reference z)
∨-reference-upper-bound Int Int Int refl = ≤-Int-Int , ≤-Int-Int
∨-reference-upper-bound Int Float Float refl = ≤-Int-Float , ≤-Float-Float
∨-reference-upper-bound Float Int Float refl = ≤-Float-Float , ≤-Int-Float
∨-reference-upper-bound Float Float Float refl = ≤-Float-Float , ≤-Float-Float
∨-reference-upper-bound Unit Unit Unit refl = ≤-Unit-Unit , ≤-Unit-Unit


∨-reference-least-upper-bound : ∀ x y z → x ∨-reference y ≡ just z → ∀ w → x ≤-reference w → y ≤-reference w → z ≤-reference w
∨-reference-least-upper-bound Int Int .Int refl w Int≤w Int≤w' = Int≤w
∨-reference-least-upper-bound Int Float .Float refl w Int≤w Float≤w = Float≤w
∨-reference-least-upper-bound Float Int .Float refl w Float≤w Int≤w = Float≤w
∨-reference-least-upper-bound Float Float .Float refl w Float≤w Float≤w' = Float≤w
∨-reference-least-upper-bound Unit Unit .Unit refl w Unit≤w Unit≤w' = Unit≤w


∧-reference-lower-bound : ∀ x y z → x ∧-reference y ≡ just z → (z ≤-reference x) × (z ≤-reference y)
∧-reference-lower-bound Int Int Int refl = ≤-Int-Int , ≤-Int-Int
∧-reference-lower-bound Int Float Int refl = ≤-Int-Int , ≤-Int-Float
∧-reference-lower-bound Float Int Int refl = ≤-Int-Float , ≤-Int-Int
∧-reference-lower-bound Float Float Float refl = ≤-Float-Float , ≤-Float-Float
∧-reference-lower-bound Unit Unit Unit refl = ≤-Unit-Unit , ≤-Unit-Unit


∧-reference-greatest-lower-bound : ∀ x y z → x ∧-reference y ≡ just z → ∀ w → w ≤-reference x → w ≤-reference y → w ≤-reference z
∧-reference-greatest-lower-bound Int Int .Int refl w w≤Int w≤Int' = w≤Int
∧-reference-greatest-lower-bound Int Float .Int refl w w≤Int w≤Float = w≤Int
∧-reference-greatest-lower-bound Float Int .Int refl w w≤Float w≤Int = w≤Int
∧-reference-greatest-lower-bound Float Float .Float refl w w≤Float w≤Float' = w≤Float
∧-reference-greatest-lower-bound Unit Unit .Unit refl w w≤Unit w≤Unit' = w≤Unit


∨-reference-≤-right : ∀ x y → x ≤-reference y → x ∨-reference y ≡ just y
∨-reference-≤-right Int Int ≤-Int-Int = refl
∨-reference-≤-right Int Float ≤-Int-Float = refl
∨-reference-≤-right Float Float ≤-Float-Float = refl
∨-reference-≤-right Unit Unit ≤-Unit-Unit = refl


∧-reference-≤-left : ∀ x y → x ≤-reference y → y ∧-reference x ≡ just x
∧-reference-≤-left Int Int ≤-Int-Int = refl
∧-reference-≤-left Int Float ≤-Int-Float = refl
∧-reference-≤-left Float Float ≤-Float-Float = refl
∧-reference-≤-left Unit Unit ≤-Unit-Unit = refl


∨-reference-defined
  : ∀ x y z
  → x ≤-reference z
  → y ≤-reference z
  → ∃[ w ] (x ∨-reference y) ≡ just w × (w ≤-reference z)
∨-reference-defined _ _ _ ≤-Int-Int ≤-Int-Int = _ , refl , ≤-Int-Int
∨-reference-defined _ _ _ ≤-Int-Float ≤-Float-Float = _ , refl , ≤-Float-Float
∨-reference-defined _ _ _ ≤-Float-Float ≤-Float-Float = _ , refl , ≤-Float-Float
∨-reference-defined _ _ _ ≤-Int-Float ≤-Int-Float = _ , refl , ≤-Int-Float
∨-reference-defined _ _ _ ≤-Float-Float ≤-Int-Float = _ , refl , ≤-Float-Float
∨-reference-defined _ _ _ ≤-Unit-Unit ≤-Unit-Unit = _ , refl , ≤-Unit-Unit


∧-reference-defined
  : ∀ x y z
  → z ≤-reference x
  → z ≤-reference y
  → ∃[ w ] (x ∧-reference y) ≡ just w × (z ≤-reference w)
∧-reference-defined _ _ _ ≤-Int-Int ≤-Int-Int = _ , refl , ≤-Int-Int
∧-reference-defined _ _ _ ≤-Int-Int ≤-Int-Float = _ , refl , ≤-Int-Int
∧-reference-defined _ _ _ ≤-Int-Float ≤-Int-Int = _ , refl , ≤-Int-Int
∧-reference-defined _ _ _ ≤-Float-Float ≤-Float-Float = _ , refl , ≤-Float-Float
∧-reference-defined _ _ _ ≤-Int-Float ≤-Int-Float = _ , refl , ≤-Int-Float
∧-reference-defined _ _ _ ≤-Unit-Unit ≤-Unit-Unit = _ , refl , ≤-Unit-Unit


∨-reference-comm : ∀ x y → x ∨-reference y ≡ y ∨-reference x
∨-reference-comm Int Int = refl
∨-reference-comm Int Float = refl
∨-reference-comm Float Int = refl
∨-reference-comm Float Float = refl
∨-reference-comm Unit Unit = refl
∨-reference-comm Int Unit = refl
∨-reference-comm Unit Int = refl
∨-reference-comm Float Unit = refl
∨-reference-comm Unit Float = refl


∧-reference-comm : ∀ x y → x ∧-reference y ≡ y ∧-reference x
∧-reference-comm Int Int = refl
∧-reference-comm Int Float = refl
∧-reference-comm Float Int = refl
∧-reference-comm Float Float = refl
∧-reference-comm Unit Unit = refl
∧-reference-comm Int Unit = refl
∧-reference-comm Unit Int = refl
∧-reference-comm Float Unit = refl
∧-reference-comm Unit Float = refl


∨-reference-assoc : ∀ x y z → (x ∨-reference y >>= λ xy → xy ∨-reference z) ≡ (y ∨-reference z >>= λ yz → x ∨-reference yz)
∨-reference-assoc Int Int Int = refl
∨-reference-assoc Int Int Float = refl
∨-reference-assoc Int Float Int = refl
∨-reference-assoc Int Float Float = refl
∨-reference-assoc Float Int Int = refl
∨-reference-assoc Float Int Float = refl
∨-reference-assoc Float Float Int = refl
∨-reference-assoc Float Float Float = refl
∨-reference-assoc Unit Unit Unit = refl
∨-reference-assoc Int Int Unit = refl
∨-reference-assoc Int Float Unit = refl
∨-reference-assoc Int Unit Int = refl
∨-reference-assoc Int Unit Float = refl
∨-reference-assoc Int Unit Unit = refl
∨-reference-assoc Float Int Unit = refl
∨-reference-assoc Float Float Unit = refl
∨-reference-assoc Float Unit Int = refl
∨-reference-assoc Float Unit Float = refl
∨-reference-assoc Float Unit Unit = refl
∨-reference-assoc Unit Int Int = refl
∨-reference-assoc Unit Int Float = refl
∨-reference-assoc Unit Int Unit = refl
∨-reference-assoc Unit Float Int = refl
∨-reference-assoc Unit Float Float = refl
∨-reference-assoc Unit Float Unit = refl
∨-reference-assoc Unit Unit Int = refl
∨-reference-assoc Unit Unit Float = refl

∧-reference-assoc : ∀ x y z → (x ∧-reference y >>= λ xy → xy ∧-reference z) ≡ (y ∧-reference z >>= λ yz → x ∧-reference yz)
∧-reference-assoc Int Int Int = refl
∧-reference-assoc Int Int Float = refl
∧-reference-assoc Int Float Int = refl
∧-reference-assoc Int Float Float = refl
∧-reference-assoc Float Int Int = refl
∧-reference-assoc Float Int Float = refl
∧-reference-assoc Float Float Int = refl
∧-reference-assoc Float Float Float = refl
∧-reference-assoc Unit Unit Unit = refl
∧-reference-assoc Int Int Unit = refl
∧-reference-assoc Int Float Unit = refl
∧-reference-assoc Int Unit Int = refl
∧-reference-assoc Int Unit Float = refl
∧-reference-assoc Int Unit Unit = refl
∧-reference-assoc Float Int Unit = refl
∧-reference-assoc Float Float Unit = refl
∧-reference-assoc Float Unit Int = refl
∧-reference-assoc Float Unit Float = refl
∧-reference-assoc Float Unit Unit = refl
∧-reference-assoc Unit Int Int = refl
∧-reference-assoc Unit Int Float = refl
∧-reference-assoc Unit Int Unit = refl
∧-reference-assoc Unit Float Int = refl
∧-reference-assoc Unit Float Float = refl
∧-reference-assoc Unit Float Unit = refl
∧-reference-assoc Unit Unit Int = refl
∧-reference-assoc Unit Unit Float = refl


∨-reference-idem : ∀ x → x ∨-reference x ≡ just x
∨-reference-idem Int = refl
∨-reference-idem Float = refl
∨-reference-idem Unit = refl



∧-reference-idem : ∀ x → x ∧-reference x ≡ just x
∧-reference-idem Int = refl
∧-reference-idem Float = refl
∧-reference-idem Unit = refl

∨-reference-reflects-≤ : ∀ x y → x ∨-reference y ≡ just y → x ≤-reference y
∨-reference-reflects-≤ Int Int refl = ≤-Int-Int
∨-reference-reflects-≤ Float Float refl = ≤-Float-Float
∨-reference-reflects-≤ Int Float refl = ≤-Int-Float
∨-reference-reflects-≤ Unit Unit refl = ≤-Unit-Unit


∧-reference-reflects-≤ : ∀ x y → x ∧-reference y ≡ just x → x ≤-reference y
∧-reference-reflects-≤ Int Int refl = ≤-Int-Int
∧-reference-reflects-≤ Int Float refl = ≤-Int-Float
∧-reference-reflects-≤ Float Float refl = ≤-Float-Float
∧-reference-reflects-≤ Unit Unit refl = ≤-Unit-Unit

∨-reference-kinding-pres : ∀ (ℓ₁ ℓ₂ : ReferencePrim) {ℓ} → let k = reference-kinding ℓ₁ in
                         reference-kinding ℓ₂ ≡ k → ℓ₁ ∨-reference ℓ₂ ≡ just ℓ → reference-kinding ℓ ≡ k
∨-reference-kinding-pres Int Int {Int} _ refl = refl
∨-reference-kinding-pres Int Float {Float} _ refl = refl
∨-reference-kinding-pres Float Int {Float} _ refl = refl
∨-reference-kinding-pres Float Float {Float} _ refl = refl
∨-reference-kinding-pres Unit Unit {Unit} _ refl = refl

∧-reference-kinding-pres : ∀ (ℓ₁ ℓ₂ : ReferencePrim) {ℓ} → let k = reference-kinding ℓ₁ in
                         reference-kinding ℓ₂ ≡ k → ℓ₁ ∧-reference ℓ₂ ≡ just ℓ → reference-kinding ℓ ≡ k
∧-reference-kinding-pres Int Int {Int} _ refl = refl
∧-reference-kinding-pres Int Float {Int} _ refl = refl
∧-reference-kinding-pres Float Int {Int} _ refl = refl
∧-reference-kinding-pres Float Float {Float} _ refl = refl
∧-reference-kinding-pres Unit Unit {Unit} _ refl = refl

reference-impl : Depends
reference-impl = record
  { Carrier = ReferencePrim
  ; _≤_ = _≤-reference_
  ; ≤-refl = ≤-reference-refl
  ; ≤-trans = ≤-reference-trans
  ; ≤-antisym = ≤-reference-antisym
  ; _∨_ = _∨-reference_
  ; _∧_ = _∧-reference_
  ; _≟-carrier_ = _≟-reference_
  ; _≤?_ = _≤?-reference_
  ; ∨-defined = ∨-reference-defined
  ; ∨-upper-bound = ∨-reference-upper-bound
  ; ∨-least-upper-bound = ∨-reference-least-upper-bound
  ; ∧-defined = ∧-reference-defined
  ; ∧-lower-bound = ∧-reference-lower-bound
  ; ∧-greatest-lower-bound = ∧-reference-greatest-lower-bound
  ; ∨-comm = ∨-reference-comm
  ; ∧-comm = ∧-reference-comm
  ; ∨-≤ = ∨-reference-≤-right
  ; ∧-≤ = ∧-reference-≤-left
  ; ∨-assoc = ∨-reference-assoc
  ; ∧-assoc = ∧-reference-assoc
  ; ∨-idem = ∨-reference-idem
  ; ∧-idem = ∧-reference-idem
  ; ∨-reflects-≤ = ∨-reference-reflects-≤
  ; ∧-reflects-≤ = ∧-reference-reflects-≤
  ; Constructor = ReferenceCtor
  ; arity = reference-arity
  ; variance = reference-variance
  ; _≟-ctor_ = _≟-reference-ctor_
  ; Kind = ReferenceKind
  ; _≟-kind_ = _≟-reference-kind_
  ; kinding = reference-kinding
  ; kinding-ctor = reference-kinding-ctor
  ; ∨-kinding-pres = ∨-reference-kinding-pres
  ; ∧-kinding-pres = ∧-reference-kinding-pres
  }