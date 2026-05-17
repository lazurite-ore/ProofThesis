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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; inspect; [_]; sym)


open import Depends

module ClosedElement {{ 𝓓 : Depends }} where

infix 5 _≼_
infix 5 _⋠_
infix 6 _⋎_
infix 7 _⋏_


data ClosedElement : Set where
  ⊤    : ClosedElement
  ⊥    : ClosedElement
  prim : Carrier → ClosedElement
  ctor : (f : Constructor) → Vec ClosedElement (arity f) → ClosedElement


_≟-closed_ : ∀ (ℓ₁ ℓ₂ : ClosedElement) → Dec (ℓ₁ ≡ ℓ₂)
⊤ ≟-closed ⊤ = yes refl
⊤ ≟-closed ⊥ = no (λ ())
⊤ ≟-closed (prim _) = no (λ ())
⊤ ≟-closed (ctor _ _) = no (λ ())
⊥ ≟-closed ⊤ = no (λ ())
⊥ ≟-closed ⊥ = yes refl
⊥ ≟-closed (prim _) = no (λ ())
⊥ ≟-closed (ctor _ _) = no (λ ())
prim x ≟-closed ⊤ = no (λ ())
prim x ≟-closed ⊥ = no (λ ())
prim x ≟-closed prim y with x ≟-carrier y
... | yes refl = yes refl
... | no ¬p = no (λ { refl → ¬p refl })
prim x ≟-closed (ctor _ _) = no (λ ())
ctor f xs ≟-closed ⊤ = no (λ ())
ctor f xs ≟-closed ⊥ = no (λ ())
ctor f xs ≟-closed (prim _) = no (λ ())
ctor f xs ≟-closed ctor g ys with f ≟-ctor g
... | no ¬p = no (λ { refl → ¬p refl })
... | yes refl with ≟-vec xs ys
  where
    ≟-vec : ∀ {n} (xs ys : Vec ClosedElement n) → Dec (xs ≡ ys)
    ≟-vec [] [] = yes refl
    ≟-vec (x ∷ xs) (y ∷ ys) with x ≟-closed y
    ... | no ¬p = no (λ { refl → ¬p refl })
    ... | yes refl with ≟-vec xs ys
    ... | yes refl = yes refl
    ... | no ¬p = no (λ { refl → ¬p refl })
... | yes refl = yes refl
... | no ¬p = no (λ { refl → ¬p refl })

ApplyVariance : Variance → ClosedElement → ClosedElement → Set
data AllVariance : {n : ℕ} → (vars : Vec Variance n) (as bs : Vec ClosedElement n) → Set

data _≼_ : ClosedElement → ClosedElement → Set where
  ≼-⊥ : ∀ {ℓ} → ⊥ ≼ ℓ
  ≼-⊤ : ∀ {ℓ} → ℓ ≼ ⊤
  ≼-prim : ∀ {x y} → x ≤ y → prim x ≼ prim y
  ≼-ctor : ∀ {f} {xs ys : Vec ClosedElement (arity f)} → AllVariance (variance f) xs ys → ctor f xs ≼ ctor f ys

_⋠_ : ClosedElement → ClosedElement → Set
_⋠_ a b = ¬ (a ≼ b)

ApplyVariance Covariant     A B = A ≼ B
ApplyVariance Contravariant A B = B ≼ A
-- ApplyVariance Invariant     A B = A ≡ B

data AllVariance where
  nil  : AllVariance [] [] []
  cons : ∀ {n} {var : Variance} {vars' : Vec Variance n} {a b : ClosedElement} {as' bs' : Vec ClosedElement n} →
         ApplyVariance var a b →
         AllVariance vars' as' bs' →
         AllVariance (var ∷ vars') (a ∷ as') (b ∷ bs')

_⋎_ : ClosedElement → ClosedElement → ClosedElement
_⋏_ : ClosedElement → ClosedElement → ClosedElement

⋎-vec : ∀ {n} (vars : Vec Variance n) → Vec ClosedElement n → Vec ClosedElement n → Vec ClosedElement n
⋏-vec : ∀ {n} (vars : Vec Variance n) → Vec ClosedElement n → Vec ClosedElement n → Vec ClosedElement n

⊤ ⋎ _ = ⊤
_ ⋎ ⊤ = ⊤
⊥ ⋎ ℓ = ℓ
ℓ ⋎ ⊥ = ℓ
prim x ⋎ prim y with x ∨ y
... | just z = prim z
... | nothing = ⊤
ctor f xs ⋎ ctor g ys with f ≟-ctor g
... | no _ = ⊤
... | yes refl = ctor f (⋎-vec (variance f) xs ys)
_ ⋎ _ = ⊤

⊤ ⋏ ℓ = ℓ
ℓ ⋏ ⊤ = ℓ
⊥ ⋏ _ = ⊥
_ ⋏ ⊥ = ⊥
prim x ⋏ prim y with x ∧ y
... | just z = prim z
... | nothing = ⊥
ctor f xs ⋏ ctor g ys with f ≟-ctor g
... | no _ = ⊥
... | yes refl = ctor f (⋏-vec (variance f) xs ys)
_ ⋏ _ = ⊥

⋎-vec [] [] [] = []
⋎-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⋎ y) ∷ ⋎-vec vars xs ys
⋎-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⋏ y) ∷ ⋎-vec vars xs ys
-- ⋎-vec (Invariant ∷ vars) (x ∷ xs) (y ∷ ys) with x ≟-closed y
-- ... | yes _ = x ∷ ⋎-vec vars xs ys
-- ... | no _ = ⊤ ∷ ⋎-vec vars xs ys

⋏-vec [] [] [] = []
⋏-vec (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⋏ y) ∷ ⋏-vec vars xs ys
⋏-vec (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = (x ⋎ y) ∷ ⋏-vec vars xs ys
-- ⋏-vec (Invariant ∷ vars) (x ∷ xs) (y ∷ ys) with x ≟-closed y
-- ... | yes _ = x ∷ ⋏-vec vars xs ys
-- ... | no _ = ⊥ ∷ ⋏-vec vars xs ys

≼-dec : ∀ ℓ₁ ℓ₂ → Dec (ℓ₁ ≼ ℓ₂)
≼-dec ⊤ ⊤ = yes ≼-⊤
≼-dec ⊤ ⊥ = no (λ ())
≼-dec ⊤ (prim _) = no (λ ())
≼-dec ⊤ (ctor _ _) = no (λ ())
≼-dec ⊥ ℓ₂ = yes ≼-⊥
≼-dec (prim x) ⊤ = yes ≼-⊤
≼-dec (prim x) ⊥ = no (λ ())
≼-dec (prim x) (prim y) with x ≤? y
... | yes p = yes (≼-prim p)
... | no ¬p = no (λ { (≼-prim p) → ¬p p })
≼-dec (prim x) (ctor _ _) = no (λ ())
≼-dec (ctor f xs) ⊤ = yes ≼-⊤
≼-dec (ctor f xs) ⊥ = no (λ ())
≼-dec (ctor f xs) (prim _) = no (λ ())
≼-dec (ctor f xs) (ctor g ys) with f ≟-ctor g
... | no ¬p = no (λ { (≼-ctor _) → ¬p refl })
... | yes refl with allVariance-dec (variance f) xs ys
  where
    applyVariance-dec : (var : Variance) (a b : ClosedElement) → Dec (ApplyVariance var a b)
    
    allVariance-dec : ∀ {n} (vars : Vec Variance n) (as bs : Vec ClosedElement n) → Dec (AllVariance vars as bs)
    allVariance-dec [] [] [] = yes nil
    allVariance-dec (var ∷ vars) (a ∷ as) (b ∷ bs) with applyVariance-dec var a b
    ... | yes p with allVariance-dec vars as bs
    ... | yes ps = yes (cons p ps)
    ... | no ¬ps = no (λ { (cons _ ps) → ¬ps ps })
    allVariance-dec (var ∷ vars) (a ∷ as) (b ∷ bs) | no ¬p = no (λ { (cons p _) → ¬p p })

    applyVariance-dec Covariant a b = ≼-dec a b
    applyVariance-dec Contravariant a b = ≼-dec b a
    -- applyVariance-dec Invariant a b with a ≟-closed b
    -- ... | yes refl = yes refl
    -- ... | no ¬p = no ¬p
    
... | yes p = yes (≼-ctor p)
... | no ¬p = no (λ { (≼-ctor p) → ¬p p })

≼-refl : ∀ {ℓ} → ℓ ≼ ℓ
≼-refl {⊤} = ≼-⊤
≼-refl {⊥} = ≼-⊥
≼-refl {prim x} = ≼-prim ≤-refl
≼-refl {ctor f xs} = ≼-ctor (allVariance-refl (variance f) xs)
  where
    applyVariance-refl : (var : Variance) (a : ClosedElement) → ApplyVariance var a a
    
    allVariance-refl : ∀ {n} (vars : Vec Variance n) (as : Vec ClosedElement n) → AllVariance vars as as
    allVariance-refl [] [] = nil
    allVariance-refl (var ∷ vars) (a ∷ as) = cons (applyVariance-refl var a) (allVariance-refl vars as)
    
    applyVariance-refl Covariant a = ≼-refl {a}
    applyVariance-refl Contravariant a = ≼-refl {a}
    -- applyVariance-refl Invariant a = refl


≼-anti-symm : ∀ {ℓ₁ ℓ₂} → ℓ₁ ≼ ℓ₂ → ℓ₂ ≼ ℓ₁ → ℓ₁ ≡ ℓ₂
≼-anti-symm ≼-⊥ ≼-⊥ = refl
≼-anti-symm ≼-⊤ ≼-⊤ = refl
≼-anti-symm (≼-prim p) (≼-prim q) = cong prim (≤-antisym p q)
≼-anti-symm (≼-ctor p) (≼-ctor q) = cong (ctor _) (allVariance-anti-symm (variance _) _ _ p q)
  where
    applyVariance-anti-symm : (var : Variance) (a b : ClosedElement)
                            → ApplyVariance var a b → ApplyVariance var b a → a ≡ b
    
    allVariance-anti-symm : ∀ {n} (vars : Vec Variance n) (as bs : Vec ClosedElement n)
                          → AllVariance vars as bs → AllVariance vars bs as → as ≡ bs
    allVariance-anti-symm [] [] [] nil nil = refl
    allVariance-anti-symm (var ∷ vars) (a ∷ as) (b ∷ bs) (cons p ps) (cons q qs) =
      cong₂ _∷_ (applyVariance-anti-symm var a b p q) (allVariance-anti-symm vars as bs ps qs)
    
    applyVariance-anti-symm Covariant a b p q = ≼-anti-symm p q
    applyVariance-anti-symm Contravariant a b p q = ≼-anti-symm q p
    -- applyVariance-anti-symm Invariant a b p q = p

≼-trans : ∀ {ℓ₁ ℓ₂ ℓ₃} → ℓ₁ ≼ ℓ₂ → ℓ₂ ≼ ℓ₃ → ℓ₁ ≼ ℓ₃
≼-trans ≼-⊥ _ = ≼-⊥
≼-trans _ ≼-⊤ = ≼-⊤
≼-trans (≼-prim p) (≼-prim q) = ≼-prim (≤-trans p q)
≼-trans (≼-ctor p) (≼-ctor q) = ≼-ctor (allVariance-trans (variance _) _ _ _ p q)
  where
    applyVariance-trans : (var : Variance) (a b c : ClosedElement)
                        → ApplyVariance var a b → ApplyVariance var b c → ApplyVariance var a c
    
    allVariance-trans : ∀ {n} (vars : Vec Variance n) (as bs cs : Vec ClosedElement n)
                      → AllVariance vars as bs → AllVariance vars bs cs → AllVariance vars as cs
    allVariance-trans [] [] [] [] nil nil = nil
    allVariance-trans (var ∷ vars) (a ∷ as) (b ∷ bs) (c ∷ cs) (cons p ps) (cons q qs) =
      cons (applyVariance-trans var a b c p q) (allVariance-trans vars as bs cs ps qs)
    
    applyVariance-trans Covariant a b c p q = ≼-trans p q
    applyVariance-trans Contravariant a b c p q = ≼-trans q p
    -- applyVariance-trans Invariant a b c p q = trans p q


⋎-comm : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋎ ℓ₂ ≡ ℓ₂ ⋎ ℓ₁
⋏-comm : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋏ ℓ₂ ≡ ℓ₂ ⋏ ℓ₁

⋎-comm ⊤ ⊤ = refl
⋎-comm ⊤ ⊥ = refl
⋎-comm ⊤ (prim x) = refl
⋎-comm ⊤ (ctor f xs) = refl
⋎-comm ⊥ ⊤ = refl
⋎-comm ⊥ ⊥ = refl
⋎-comm ⊥ (prim x) = refl
⋎-comm ⊥ (ctor f xs) = refl
⋎-comm (prim x) ⊤ = refl
⋎-comm (prim x) ⊥ = refl
⋎-comm (prim x) (prim y) rewrite ∨-comm x y
  with y ∨ x
... | just z = refl
... | nothing = refl
⋎-comm (prim x) (ctor f ys) = refl
⋎-comm (ctor f xs) ⊤ = refl
⋎-comm (ctor f xs) ⊥ = refl
⋎-comm (ctor f xs) (prim y) = refl
⋎-comm (ctor f xs) (ctor g ys) with f ≟-ctor g | g ≟-ctor f
... | no ¬p | no ¬q = refl
... | yes refl | no ¬q = ⊥-elim (¬q refl)
... | no ¬p | yes refl = ⊥-elim (¬p refl)
... | yes refl | yes refl = cong (ctor f) (⋎-vec-comm (variance f) xs ys)
  where
    ⋎-vec-comm : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) 
               → ⋎-vec vars xs ys ≡ ⋎-vec vars ys xs
    ⋎-vec-comm [] [] [] = refl
    ⋎-vec-comm (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋎-comm x y) (⋎-vec-comm vars xs ys)
    ⋎-vec-comm (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋏-comm x y) (⋎-vec-comm vars xs ys)

⋏-comm ⊤ ⊤ = refl
⋏-comm ⊤ ⊥ = refl
⋏-comm ⊤ (prim x) = refl
⋏-comm ⊤ (ctor f xs) = refl
⋏-comm ⊥ ⊤ = refl
⋏-comm ⊥ ⊥ = refl
⋏-comm ⊥ (prim x) = refl
⋏-comm ⊥ (ctor f xs) = refl
⋏-comm (prim x) ⊤ = refl
⋏-comm (prim x) ⊥ = refl
⋏-comm (prim x) (prim y) rewrite ∧-comm x y
  with y ∧ x
... | just z = refl
... | nothing = refl
⋏-comm (prim x) (ctor f ys) = refl
⋏-comm (ctor f xs) ⊤ = refl
⋏-comm (ctor f xs) ⊥ = refl
⋏-comm (ctor f xs) (prim y) = refl
⋏-comm (ctor f xs) (ctor g ys) with f ≟-ctor g | g ≟-ctor f
... | yes refl | yes refl = cong (ctor f) (⋏-vec-comm (variance f) xs ys)
  where
    ⋏-vec-comm : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) 
               → ⋏-vec vars xs ys ≡ ⋏-vec vars ys xs
    ⋏-vec-comm [] [] [] = refl
    ⋏-vec-comm (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋏-comm x y) (⋏-vec-comm vars xs ys)
    ⋏-vec-comm (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋎-comm x y) (⋏-vec-comm vars xs ys)
... | no ¬p | no ¬q = refl
... | yes refl | no ¬q = ⊥-elim (¬q refl)
... | no ¬p | yes refl = ⊥-elim (¬p refl)
  where
    ⋏-vec-comm : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) 
               → ⋏-vec vars xs ys ≡ ⋏-vec vars ys xs
    ⋏-vec-comm [] [] [] = refl
    ⋏-vec-comm (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋏-comm x y) (⋏-vec-comm vars xs ys)
    ⋏-vec-comm (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cong₂ _∷_ (⋎-comm x y) (⋏-vec-comm vars xs ys)


⋎-idem : ∀ ℓ → (ℓ ⋎ ℓ) ≡ ℓ
⋏-idem : ∀ ℓ → (ℓ ⋏ ℓ) ≡ ℓ

⋎-idem ⊤ = refl
⋎-idem ⊥ = refl
⋎-idem (prim x) rewrite ∨-idem x = refl
⋎-idem (ctor f x)
  with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = cong (ctor f) (⋎-vec-idem (variance f) x)
  where
    ⋎-vec-idem : ∀ {n} → (vars : Vec Variance n) → (v : Vec ClosedElement n) → ⋎-vec vars v v ≡ v
    ⋎-vec-idem [] [] = refl
    ⋎-vec-idem (Covariant ∷ vars) (x ∷ v) = 
      cong₂ _∷_ (⋎-idem x) (⋎-vec-idem vars v)
    ⋎-vec-idem (Contravariant ∷ vars) (x ∷ v) = 
      cong₂ _∷_ (⋏-idem x) (⋎-vec-idem vars v)

⋏-idem ⊤ = refl
⋏-idem ⊥ = refl
⋏-idem (prim x) rewrite ∧-idem x = refl
⋏-idem (ctor f x) with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = cong (ctor f) (⋏-vec-idem (variance f) x)
  where
    ⋏-vec-idem : ∀ {n} → (vars : Vec Variance n) → (v : Vec ClosedElement n) → ⋏-vec vars v v ≡ v
    ⋏-vec-idem [] [] = refl
    ⋏-vec-idem (Covariant ∷ vars) (x ∷ v) = 
      cong₂ _∷_ (⋏-idem x) (⋏-vec-idem vars v)
    ⋏-vec-idem (Contravariant ∷ vars) (x ∷ v) = 
      cong₂ _∷_ (⋎-idem x) (⋏-vec-idem vars v)

-- ⋎-absorbs-⋏ : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋎ (ℓ₁ ⋏ ℓ₂) ≡ ℓ₁
-- ⋏-absorbs-⋎ : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋏ (ℓ₁ ⋎ ℓ₂) ≡ ℓ₁

⊤-absorbs-⋎ : ∀ ℓ → ℓ ⋎ ⊤ ≡ ⊤
⊤-absorbs-⋎ ⊤ = refl
⊤-absorbs-⋎ ⊥ = refl
⊤-absorbs-⋎ (prim x) = refl
⊤-absorbs-⋎ (ctor f xs) = refl

⊥-absorbs-⋏ : ∀ ℓ → ℓ ⋏ ⊥ ≡ ⊥
⊥-absorbs-⋏ ⊤ = refl
⊥-absorbs-⋏ ⊥ = refl
⊥-absorbs-⋏ (prim x) = refl
⊥-absorbs-⋏ (ctor f xs) = refl

⊥-⋎-ident : ∀ ℓ → ℓ ⋎ ⊥ ≡ ℓ
⊤-⋏-ident : ∀ ℓ → ℓ ⋏ ⊤ ≡ ℓ

⊥-⋎-ident ⊤ = refl
⊥-⋎-ident ⊥ = refl
⊥-⋎-ident (prim x) = refl
⊥-⋎-ident (ctor f xs) with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = refl

⊤-⋏-ident ⊤ = refl
⊤-⋏-ident ⊥ = refl
⊤-⋏-ident (prim x) = refl
⊤-⋏-ident (ctor f xs) with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = refl

⋎-least-upper-bound : ∀ {ℓ₁ ℓ₂ ℓ₃} → ℓ₁ ≼ ℓ₃ → ℓ₂ ≼ ℓ₃ → (ℓ₁ ⋎ ℓ₂) ≼ ℓ₃
⋏-greatest-lower-bound : ∀ {ℓ₁ ℓ₂ ℓ₃} → ℓ₃ ≼ ℓ₁ → ℓ₃ ≼ ℓ₂ → ℓ₃ ≼ (ℓ₁ ⋏ ℓ₂)

⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} ≼-⊥ ≼₂ rewrite trans (⋎-comm ⊥ ℓ₂) (⊥-⋎-ident ℓ₂) = ≼₂
⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} ≼-⊤ ≼₂ = ≼-⊤
⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-prim x) ≼-⊥ = ≼-prim x
⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-prim ≤₁) (≼-prim ≤₂)
  using _ , eq , ≤₁' ← ∨-defined _ _ _ ≤₁ ≤₂
  rewrite eq = ≼-prim ≤₁'
⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-ctor x) ≼-⊥ = ≼-ctor x
⋎-least-upper-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-ctor {f} x) (≼-ctor x₁) with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = ≼-ctor (⋎-vec-least-upper-bound _ _ _ _ x x₁)
  where
    ⋎-vec-least-upper-bound : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec ClosedElement n)
                            → AllVariance vars xs zs → AllVariance vars ys zs 
                            → AllVariance vars (⋎-vec vars xs ys) zs
    ⋎-vec-least-upper-bound [] [] [] [] nil nil = nil
    ⋎-vec-least-upper-bound (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) (cons p ps) (cons q qs)
      = cons (⋎-least-upper-bound p q) (⋎-vec-least-upper-bound vars xs ys zs ps qs)
    ⋎-vec-least-upper-bound (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) (cons p ps) (cons q qs)
      rewrite ⋏-comm x y
      = cons (⋏-greatest-lower-bound q p) (⋎-vec-least-upper-bound vars xs ys zs ps qs)

⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} ≼-⊥ ≼₂ = ≼-⊥
⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} ≼-⊤ ≼₂ = ≼₂
⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-prim x) ≼-⊤ = ≼-prim x
⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-prim ≤₁) (≼-prim ≤₂)
  using _ , eq , ≤₁' ← ∧-defined _ _ _ ≤₁ ≤₂
  rewrite eq = ≼-prim ≤₁'
⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-ctor x) ≼-⊤ = ≼-ctor x
⋏-greatest-lower-bound {ℓ₁} {ℓ₂} {ℓ₃} (≼-ctor {f} x) (≼-ctor x₁) with f ≟-ctor f
... | no ne = ⊥-elim (ne refl)
... | yes refl = ≼-ctor (⋏-vec-greatest-lower-bound _ _ _ _ x x₁)
  where
    ⋏-vec-greatest-lower-bound : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec ClosedElement n)
                               → AllVariance vars zs xs → AllVariance vars zs ys
                               → AllVariance vars zs (⋏-vec vars xs ys)
    ⋏-vec-greatest-lower-bound [] [] [] [] nil nil = nil
    ⋏-vec-greatest-lower-bound (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) (cons p ps) (cons q qs)
      = cons (⋏-greatest-lower-bound p q) (⋏-vec-greatest-lower-bound vars xs ys zs ps qs)
    ⋏-vec-greatest-lower-bound (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) (cons p ps) (cons q qs)
      rewrite ⋎-comm y x
      = cons (⋎-least-upper-bound p q) (⋏-vec-greatest-lower-bound vars xs ys zs ps qs)

⋎-≼-left : ∀ ℓ₁ ℓ₂ → ℓ₁ ≼ (ℓ₁ ⋎ ℓ₂)
⋎-≼-right : ∀ ℓ₁ ℓ₂ → ℓ₂ ≼ (ℓ₁ ⋎ ℓ₂)
⋏-≼-left : ∀ ℓ₁ ℓ₂ → (ℓ₁ ⋏ ℓ₂) ≼ ℓ₁
⋏-≼-right : ∀ ℓ₁ ℓ₂ → (ℓ₁ ⋏ ℓ₂) ≼ ℓ₂

⋏-≼-left ⊤ ℓ₂ = ≼-⊤
⋏-≼-left ⊥ ℓ₂ rewrite trans (⋏-comm ⊥ ℓ₂) (⊥-absorbs-⋏ ℓ₂) = ≼-⊥
⋏-≼-left (prim x) ⊤ = ≼-refl
⋏-≼-left (prim x) ⊥ = ≼-⊥
⋏-≼-left (prim x) (prim y) with x ∧ y | inspect (x ∧_) y
... | just z | [ eq ] = ≼-prim (proj₁ (∧-lower-bound x y z eq))
... | nothing | _ = ≼-⊥
⋏-≼-left (prim x) (ctor f ys) = ≼-⊥
⋏-≼-left (ctor f xs) ⊤ = ≼-refl
⋏-≼-left (ctor f xs) ⊥ = ≼-⊥
⋏-≼-left (ctor f xs) (prim y) = ≼-⊥
⋏-≼-left (ctor f xs) (ctor g ys) with f ≟-ctor g
... | no _ = ≼-⊥
... | yes refl = ≼-ctor (⋏-vec-≼-left (variance f) xs ys)
  where
    ⋏-vec-≼-left : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n)
                  → AllVariance vars (⋏-vec vars xs ys) xs
    ⋏-vec-≼-left [] [] [] = nil
    ⋏-vec-≼-left (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cons (⋏-≼-left x y) (⋏-vec-≼-left vars xs ys)
    ⋏-vec-≼-left (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys)
      rewrite ⋎-comm x y
      = cons (⋎-≼-right y x) (⋏-vec-≼-left vars xs ys)

⋎-≼-left ⊤ ℓ₂ = ≼-⊤
⋎-≼-left ⊥ ℓ₂ = ≼-⊥
⋎-≼-left (prim x) ⊤ = ≼-⊤
⋎-≼-left (prim x) ⊥ = ≼-refl
⋎-≼-left (prim x) (prim y) with x ∨ y | inspect (x ∨_) y
... | just z | [ eq ] = ≼-prim (proj₁ (∨-upper-bound x y z eq))
... | nothing | _ = ≼-⊤
⋎-≼-left (prim x) (ctor _ _) = ≼-⊤
⋎-≼-left (ctor f xs) ⊤ = ≼-⊤
⋎-≼-left (ctor f xs) ⊥ = ≼-refl
⋎-≼-left (ctor f xs) (prim _) = ≼-⊤
⋎-≼-left (ctor f xs) (ctor g ys) with f ≟-ctor g
... | no _ = ≼-⊤
... | yes refl = ≼-ctor (⋎-vec-≼-left (variance f) xs ys)
  where
    ⋎-vec-≼-left : ∀ {n} (vars : Vec Variance n) (xs ys : Vec ClosedElement n) 
                 → AllVariance vars xs (⋎-vec vars xs ys)
    ⋎-vec-≼-left [] [] [] = nil
    ⋎-vec-≼-left (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cons (⋎-≼-left x y) (⋎-vec-≼-left vars xs ys)
    ⋎-vec-≼-left (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) = 
      cons (⋏-≼-left x y) (⋎-vec-≼-left vars xs ys)

⋎-≼-right ℓ₁ ℓ₂ rewrite ⋎-comm ℓ₁ ℓ₂ = ⋎-≼-left ℓ₂ ℓ₁

⋏-≼-right ℓ₁ ℓ₂ rewrite ⋏-comm ℓ₁ ℓ₂ = ⋏-≼-left ℓ₂ ℓ₁



⋎-assoc : ∀ ℓ₁ ℓ₂ ℓ₃ → ℓ₁ ⋎ (ℓ₂ ⋎ ℓ₃) ≡ (ℓ₁ ⋎ ℓ₂) ⋎ ℓ₃
⋏-assoc : ∀ ℓ₁ ℓ₂ ℓ₃ → ℓ₁ ⋏ (ℓ₂ ⋏ ℓ₃) ≡ (ℓ₁ ⋏ ℓ₂) ⋏ ℓ₃


⋎-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec ClosedElement n)
                → ⋎-vec vars xs (⋎-vec vars ys zs) ≡ ⋎-vec vars (⋎-vec vars xs ys) zs
⋎-vec-assoc [] [] [] [] = refl
⋎-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (⋎-assoc x y z) (⋎-vec-assoc vars xs ys zs)
⋎-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (⋏-assoc x y z) (⋎-vec-assoc vars xs ys zs)


⋎-assoc ⊤ ℓ₂ ℓ₃ = refl
⋎-assoc ⊥ ℓ₂ ℓ₃ = trans (⋎-comm ⊥ (ℓ₂ ⋎ ℓ₃)) (trans (⊥-⋎-ident (ℓ₂ ⋎ ℓ₃)) (sym (cong (_⋎ ℓ₃) (trans (sym (⋎-comm ℓ₂ ⊥)) (⊥-⋎-ident ℓ₂)))))
⋎-assoc (prim x) ⊤ ℓ₃ = refl
⋎-assoc (prim x) ⊥ ℓ₃ = cong (prim x ⋎_) (trans (⋎-comm ⊥ ℓ₃) (⊥-⋎-ident ℓ₃))
⋎-assoc (prim x) (prim y) ⊤ = sym (⊤-absorbs-⋎ (prim x ⋎ prim y))
⋎-assoc (prim x) (prim y) ⊥ = sym (⊥-⋎-ident (prim x ⋎ prim y))
⋎-assoc (prim x) (prim y) (prim z) with x ∨ y | y ∨ z | inspect (x ∨_) y | inspect (y ∨_) z 
⋎-assoc (prim x) (prim y) (prim z) | just w | just u | [ eq₁ ] | [ eq₂ ]
  with w ∨ z | x ∨ u | inspect (w ∨_) z | inspect (x ∨_) u
... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong prim (sym (∨-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃))
... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∨-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
⋎-assoc (prim x) (prim y) (prim z) | nothing | just w | [ eq₁ ] | [ eq₂ ]
  with x ∨ w | inspect (x ∨_) w
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
⋎-assoc (prim x) (prim y) (prim z) | just w | nothing | [ eq₁ ] | [ eq₂ ]
  with w ∨ z | inspect (w ∨_) z
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∨-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
⋎-assoc (prim x) (prim y) (prim z) | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
⋎-assoc (prim x) (prim y) (ctor _ _) with x ∨ y
... | just _ = refl
... | nothing = refl
⋎-assoc (prim x) (ctor _ _) ⊤ = refl
⋎-assoc (prim x) (ctor _ _) ⊥ = refl
⋎-assoc (prim x) (ctor _ _) (prim x₁) = refl
⋎-assoc (prim x) (ctor f _) (ctor g x₁) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋎-assoc (ctor f xs) ⊤ ℓ₃ = refl
⋎-assoc (ctor f xs) ⊥ ℓ₃ = cong (ctor f xs ⋎_) (trans (⋎-comm ⊥ ℓ₃) (⊥-⋎-ident ℓ₃))
⋎-assoc (ctor f xs) (prim x) ⊤ = refl
⋎-assoc (ctor f xs) (prim x) ⊥ = refl
⋎-assoc (ctor f xs) (prim x) (prim y) with x ∨ y
... | just _ = refl
... | nothing = refl
⋎-assoc (ctor f xs) (prim x) (ctor f₁ x₁) = refl
⋎-assoc (ctor f xs) (ctor g x) ⊤ with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋎-assoc (ctor f xs) (ctor g x) ⊥ with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋎-assoc (ctor f xs) (ctor g x) (prim x₁) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋎-assoc (ctor f xs) (ctor g x) (ctor h x₁) with f ≟-ctor g
⋎-assoc (ctor f xs) (ctor g x) (ctor h x₁) | yes refl with f ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor f
... | yes refl = cong (ctor f) (⋎-vec-assoc (variance f) xs x x₁)
... | no neq = ⊥-elim (neq refl)
⋎-assoc (ctor f xs) (ctor g x) (ctor h x₁) | no neq with g ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor g
... | yes refl = ⊥-elim (neq refl)
... | no neq = refl


⋏-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec ClosedElement n)
                → ⋏-vec vars xs (⋏-vec vars ys zs) ≡ ⋏-vec vars (⋏-vec vars xs ys) zs
⋏-vec-assoc [] [] [] [] = refl
⋏-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (⋏-assoc x y z) (⋏-vec-assoc vars xs ys zs)
⋏-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  cong₂ _∷_ (⋎-assoc x y z) (⋏-vec-assoc vars xs ys zs)

⋏-assoc ⊤ ℓ₂ ℓ₃ = refl
⋏-assoc ⊥ ℓ₂ ℓ₃ = trans (⋏-comm ⊥ (ℓ₂ ⋏ ℓ₃)) (trans (⊥-absorbs-⋏ (ℓ₂ ⋏ ℓ₃)) (sym (trans (cong (_⋏ ℓ₃) (trans (⋏-comm ⊥ ℓ₂) (⊥-absorbs-⋏ ℓ₂))) (trans (⋏-comm ⊥ ℓ₃) (⊥-absorbs-⋏ ℓ₃)))))
⋏-assoc (prim x) ⊤ ℓ₃ = refl
⋏-assoc (prim x) ⊥ ℓ₃ = trans (cong (prim x ⋏_) (trans (⋏-comm ⊥ ℓ₃) (⊥-absorbs-⋏ ℓ₃))) (sym (trans (⋏-comm ⊥ ℓ₃) (⊥-absorbs-⋏ ℓ₃)))
⋏-assoc (prim x) (prim y) ⊤ = sym (⊤-⋏-ident (prim x ⋏ prim y))
⋏-assoc (prim x) (prim y) ⊥ = sym (⊥-absorbs-⋏ (prim x ⋏ prim y))
⋏-assoc (prim x) (prim y) (prim z) with x ∧ y | y ∧ z | inspect (x ∧_) y | inspect (y ∧_) z 
⋏-assoc (prim x) (prim y) (prim z) | just w | just u | [ eq₁ ] | [ eq₂ ]
  with w ∧ z | x ∧ u | inspect (w ∧_) z | inspect (x ∧_) u
... | just a | just b | [ eq₃ ] | [ eq₄ ] = cong prim (sym (∧-assoc-special _ _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃))
... | just a | nothing | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-1 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | just b | [ eq₃ ] | [ eq₄ ] = ⊥-elim (∧-assoc-contra-2 _ _ _ _ _ _ eq₂ eq₁ eq₄ eq₃)
... | nothing | nothing | [ eq₃ ] | [ eq₄ ] = refl
⋏-assoc (prim x) (prim y) (prim z) | nothing | just w | [ eq₁ ] | [ eq₂ ]
  with x ∧ w | inspect (x ∧_) w
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-3 _ _ _ _ _ eq₂ eq₁ eq₃)
⋏-assoc (prim x) (prim y) (prim z) | just w | nothing | [ eq₁ ] | [ eq₂ ]
  with w ∧ z | inspect (w ∧_) z
... | nothing | [ eq₃ ] = refl
... | just _ | [ eq₃ ] = ⊥-elim (∧-assoc-contra-4 _ _ _ _ _ eq₂ eq₁ eq₃)
⋏-assoc (prim x) (prim y) (prim z) | nothing | nothing | [ eq₁ ] | [ eq₂ ] = refl
⋏-assoc (prim x) (prim y) (ctor _ _) with x ∧ y
... | just _ = refl
... | nothing = refl
⋏-assoc (prim x) (ctor _ _) ⊤ = refl
⋏-assoc (prim x) (ctor _ _) ⊥ = refl
⋏-assoc (prim x) (ctor _ _) (prim x₁) = refl
⋏-assoc (prim x) (ctor f _) (ctor g x₁) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋏-assoc (ctor f xs) ⊤ ℓ₃ = refl
⋏-assoc (ctor f xs) ⊥ ℓ₃ = trans (trans (cong (ctor f xs ⋏_) (trans (⋏-comm ⊥ ℓ₃) (⊥-absorbs-⋏ ℓ₃))) (sym (⊥-absorbs-⋏ ℓ₃))) (⋏-comm ℓ₃ ⊥) --cong (ctor f xs ⋏_) (trans (⋏-comm ⊥ ℓ₃) (⊥-absorbs-⋏ ℓ₃))
⋏-assoc (ctor f xs) (prim x) ⊤ = refl
⋏-assoc (ctor f xs) (prim x) ⊥ = refl
⋏-assoc (ctor f xs) (prim x) (prim y) with x ∧ y
... | just _ = refl
... | nothing = refl
⋏-assoc (ctor f xs) (prim x) (ctor f₁ x₁) = refl
⋏-assoc (ctor f xs) (ctor g x) ⊤ with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋏-assoc (ctor f xs) (ctor g x) ⊥ with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋏-assoc (ctor f xs) (ctor g x) (prim x₁) with f ≟-ctor g
... | yes refl = refl
... | no _ = refl
⋏-assoc (ctor f xs) (ctor g x) (ctor h x₁) with f ≟-ctor g
⋏-assoc (ctor f xs) (ctor g x) (ctor h x₁) | yes refl with f ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor f
... | yes refl = cong (ctor f) (⋏-vec-assoc (variance f) xs x x₁)
... | no neq = ⊥-elim (neq refl)
⋏-assoc (ctor f xs) (ctor g x) (ctor h x₁) | no neq with g ≟-ctor h
... | no _ = refl
... | yes refl
  with f ≟-ctor g
... | yes refl = ⊥-elim (neq refl)
... | no neq = refl

-- ℓ₁ ; ℓ₂
-- ℓ₃ ; ℓ₄

≼-mono-≼ : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄} → ℓ₁ ≼ ℓ₂ → ℓ₃ ≼ ℓ₁ → ℓ₂ ≼ ℓ₄ → ℓ₃ ≼ ℓ₄

≼-mono-≼-many
  : ∀ {n} {vars : Vec Variance n} {xs₁ xs₂ xs₃ xs₄ : Vec ClosedElement n}
  → AllVariance vars xs₁ xs₂
  → AllVariance vars xs₃ xs₁
  → AllVariance vars xs₂ xs₄
  → AllVariance vars xs₃ xs₄
≼-mono-≼-many {n} {[]} nil nil nil = nil
≼-mono-≼-many {n} {Covariant ∷ vars} (cons ≼₁ All₁) (cons ≼₂ All₂) (cons ≼₃ All₃)
  = cons (≼-mono-≼ ≼₁ ≼₂ ≼₃) (≼-mono-≼-many All₁ All₂ All₃)
≼-mono-≼-many {n} {Contravariant ∷ vars} (cons ≼₁ All₁) (cons ≼₂ All₂) (cons ≼₃ All₃)
  = cons (≼-mono-≼ ≼₁ ≼₃ ≼₂) (≼-mono-≼-many All₁ All₂ All₃)

≼-mono-≼ ≼-⊥ ≼-⊥ ≼₃ = ≼-⊥
≼-mono-≼ ≼-⊤ ≼₂ ≼-⊤ = ≼-⊤
≼-mono-≼ (≼-prim x) ≼-⊥ ≼₃ = ≼-⊥
≼-mono-≼ (≼-prim ≤₁) (≼-prim ≤₂) ≼-⊤ = ≼-⊤
≼-mono-≼ (≼-prim ≤₁) (≼-prim ≤₂) (≼-prim ≤₃) = ≼-prim (≤-trans (≤-trans ≤₂ ≤₁) ≤₃)
≼-mono-≼ (≼-ctor x) ≼-⊥ ≼₃ = ≼-⊥
≼-mono-≼ (≼-ctor x) (≼-ctor x₁) ≼-⊤ = ≼-⊤
≼-mono-≼ (≼-ctor x) (≼-ctor x₁) (≼-ctor x₂) = ≼-ctor (≼-mono-≼-many x x₁ x₂)

≟-ctor-refl : ∀ (f : Constructor) → f ≟-ctor f ≡ yes refl
≟-ctor-refl f with f ≟-ctor f
... | yes refl = refl
... | no ne = ⊥-elim (ne refl)

⋎-≼ : ∀ {ℓ₁ ℓ₂} → ℓ₁ ≼ ℓ₂ → ℓ₁ ⋎ ℓ₂ ≡ ℓ₂
⋏-≼ : ∀ {ℓ₁ ℓ₂} → ℓ₁ ≼ ℓ₂ → ℓ₂ ⋏ ℓ₁ ≡ ℓ₁

⋎-≼-vec : ∀ {n} {vars : Vec Variance n} {xs ys} → AllVariance vars xs ys → ⋎-vec vars xs ys ≡ ys
⋎-≼-vec {vars = []} nil = refl
⋎-≼-vec {vars = Covariant ∷ vars} (cons x₁ all) = cong₂ _∷_ (⋎-≼ x₁) (⋎-≼-vec all)
⋎-≼-vec {vars = Contravariant ∷ vars} (cons x₁ all) = cong₂ _∷_ (⋏-≼ x₁) (⋎-≼-vec all)

⋏-≼-vec : ∀ {n} {vars : Vec Variance n} {xs ys} → AllVariance vars ys xs → ⋏-vec vars xs ys ≡ ys
⋏-≼-vec {vars = []} nil = refl
⋏-≼-vec {vars = Covariant ∷ vars} (cons x₁ all) = cong₂ _∷_ (⋏-≼ x₁) (⋏-≼-vec all)
⋏-≼-vec {vars = Contravariant ∷ vars} (cons x₁ all) = cong₂ _∷_ (⋎-≼ x₁) (⋏-≼-vec all)

⋎-≼ {ℓ₁} {ℓ₂} ≼-⊥ = trans (⋎-comm ⊥ ℓ₂) (⊥-⋎-ident ℓ₂)
⋎-≼ {ℓ₁} {ℓ₂} ≼-⊤ = ⊤-absorbs-⋎ ℓ₁
⋎-≼ (≼-prim x) rewrite ∨-≤ _ _ x = refl
⋎-≼ (≼-ctor {f} x) rewrite ≟-ctor-refl f = cong (ctor f) (⋎-≼-vec x)

⋏-≼ {ℓ₁} {ℓ₂} ≼-⊥ = ⊥-absorbs-⋏ ℓ₂
⋏-≼ {ℓ₁} {ℓ₂} ≼-⊤ = refl
⋏-≼ (≼-prim x) rewrite ∧-≤ _ _ x = refl
⋏-≼ (≼-ctor {f} x) rewrite ≟-ctor-refl f = cong (ctor f) (⋏-≼-vec x)


⋠ctor→¬variance
  : ∀ {f xs ys}
  → ctor f xs ⋠ ctor f ys
  → ¬ (AllVariance (variance f) xs ys)
⋠ctor→¬variance ⋠₁ var = ⋠₁ (≼-ctor var)



≼-vec-trans
  : ∀ {n} {vars : Vec Variance n} {xs₁ xs₂ xs₃ : Vec ClosedElement n}
  → AllVariance vars xs₁ xs₂
  → AllVariance vars xs₂ xs₃
  ---------------------------------
  → AllVariance vars xs₁ xs₃
≼-vec-trans {_} {[]} {[]} {[]} {[]} nil nil = nil
≼-vec-trans {_} {Covariant ∷ vars} (cons ≼₁ All₁) (cons ≼₂ All₂) = cons (≼-trans ≼₁ ≼₂) (≼-vec-trans All₁ All₂)
≼-vec-trans {_} {Contravariant ∷ vars} (cons ≼₁ All₁) (cons ≼₂ All₂) = cons (≼-trans ≼₂ ≼₁) (≼-vec-trans All₁ All₂)


⋠-mono-⋠ : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄} → ℓ₃ ⋠ ℓ₄ → ℓ₃ ≼ ℓ₁ → ℓ₂ ≼ ℓ₄ → ℓ₁ ⋠ ℓ₂

⋠-mono-⋠-many
  : ∀ {n} {vars : Vec Variance n} {xs₁ xs₂ xs₃ xs₄ : Vec ClosedElement n}
  → ¬ AllVariance vars xs₃ xs₄
  →   AllVariance vars xs₃ xs₁
  →   AllVariance vars xs₂ xs₄
  ---------------------------------
  → ¬ AllVariance vars xs₁ xs₂
⋠-mono-⋠-many {_} {[]} {[]} {[]} {[]} {[]} ⋠₁ ≼₁ ≼₂ ≼₃ = ⋠₁ nil
⋠-mono-⋠-many {_} {Covariant ∷ vars} ⋠₁ (cons ≼₁ All₁) (cons ≼₂ All₂) (cons ≼₃ All₃)
  = ⋠₁ (cons (≼-trans (≼-trans ≼₁ ≼₃) ≼₂) (≼-vec-trans (≼-vec-trans All₁ All₃) All₂))
⋠-mono-⋠-many {_} {Contravariant ∷ vars} ⋠₁ (cons ≼₁ All₁) (cons ≼₂ All₂) (cons ≼₃ All₃)
  = ⋠₁ (cons (≼-trans (≼-trans ≼₂ ≼₃) ≼₁) (≼-vec-trans (≼-vec-trans All₁ All₃) All₂))


⋠-mono-⋠ ⋠₁ ≼-⊥ ≼₂ ≼₃ = ⋠₁ ≼-⊥
⋠-mono-⋠ ⋠₁ ≼-⊤ ≼-⊤ ≼-⊤ = ⋠₁ ≼-⊤
⋠-mono-⋠ ⋠₁ (≼-prim x) ≼-⊤ ≼₃ = ⋠₁ ≼-⊤
⋠-mono-⋠ ⋠₁ (≼-prim x) (≼-prim x₂) (≼-prim x₁) = ⋠₁ (≼-prim (≤-trans (≤-trans x x₁) x₂))
⋠-mono-⋠ ⋠₁ (≼-ctor x) ≼-⊤ ≼₃ = ⋠₁ ≼-⊤
⋠-mono-⋠ ⋠₁ (≼-ctor x) (≼-ctor x₁) (≼-ctor x₂) = ⋠₁ (≼-ctor (≼-vec-trans (≼-vec-trans x x₂) x₁))


-- ⋏-assoc ⊤ ℓ₂ ℓ₃ = refl
-- ⋏-assoc ⊥ ℓ₂ ℓ₃ = refl
-- ⋏-assoc (prim x) ⊤ ℓ₃ = refl
-- ⋏-assoc (prim x) ⊥ ℓ₃ = refl
-- ⋏-assoc (prim x) (prim y) ⊤ = refl
-- ⋏-assoc (prim x) (prim y) ⊥ = refl
-- ⋏-assoc (prim x) (prim y) (prim z)
--   with x ∧ y | inspect (x ∧_) y
-- ... | just xy | [ eq-xy ]
--   with xy ∧ z | inspect (xy ∧_) z
-- ...   | just xyz | [ eq-xyz ]
--   with y ∧ z | inspect (y ∧_) z
-- ...     | just yz | [ eq-yz ]
--   with x ∧ yz | inspect (x ∧_) yz
-- ...       | just x-yz | [ eq-x-yz ]
--   rewrite ∧-assoc x y z xy yz xyz eq-xy eq-yz eq-xyz eq-x-yz = refl
-- ...       | nothing | [ eq-x-yz ] = ⊥-elim (∧-assoc-contra x y z xy yz xyz eq-xy eq-yz eq-xyz eq-x-yz)
-- ...     | nothing | [ eq-yz ] = ⊥-elim (∧-assoc-contra x y z xy yz xyz eq-xy eq-yz eq-xyz eq-yz)
-- ...   | nothing | [ eq-xyz ] = refl
-- ... | nothing | [ eq-xy ]
--   with y ∧ z | inspect (y ∧_) z
-- ...   | just yz | [ eq-yz ]
--   with x ∧ yz | inspect (x ∧_) yz
-- ...     | just x-yz | [ eq-x-yz ] = ⊥-elim (∧-assoc-contra' x y z xy yz x-yz eq-xy eq-yz eq-x-yz)
-- ...     | nothing | [ eq-x-yz ] = refl
-- ...   | nothing | [ eq-yz ] = refl
-- ⋏-assoc (prim x) (prim y) (ctor _ _) = refl
-- ⋏-assoc (prim x) (ctor _ _) ℓ₃ = refl
-- ⋏-assoc (ctor f xs) ℓ₂ ℓ₃ with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   with ℓ₂ | ℓ₃
-- ...   | ⊤ | _ = refl
-- ...   | ⊥ | _ = refl
-- ...   | prim _ | _ = refl
-- ...   | ctor g ys | ⊤ = refl
-- ...   | ctor g ys | ⊥ = refl
-- ...   | ctor g ys | prim _ = refl
-- ...   | ctor g ys | ctor h zs
--     with g ≟-ctor h
-- ...     | no _ = refl
-- ...     | yes refl
--     with f ≟-ctor g
-- ...       | no _ = refl
-- ...       | yes refl
--     with f ≟-ctor h
-- ...         | no _ = refl
-- ...         | yes refl = cong (ctor f) (⋏-vec-assoc (variance f) xs ys zs)
--   where
--     ⋏-vec-assoc : ∀ {n} (vars : Vec Variance n) (xs ys zs : Vec ClosedElement n)
--                 → ⋏-vec vars xs (⋏-vec vars ys zs) ≡ ⋏-vec vars (⋏-vec vars xs ys) zs
--     ⋏-vec-assoc [] [] [] [] = refl
--     ⋏-vec-assoc (Covariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
--       cong₂ _∷_ (⋏-assoc x y z) (⋏-vec-assoc vars xs ys zs)
--     ⋏-vec-assoc (Contravariant ∷ vars) (x ∷ xs) (y ∷ ys) (z ∷ zs) =
--       cong₂ _∷_ (⋎-assoc x y z) (⋏-vec-assoc vars xs ys zs)