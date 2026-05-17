open import Data.Nat using (ℕ)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Maybe
open import Data.Vec
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Function using (case_of_)
import Level

module Depends where

data Variance : Set where
  Covariant     : Variance
  Contravariant : Variance
  -- Invariant     : Variance

record Depends : Set₁ where
  
  infix 5 _∨_
  infix 6 _∧_
 
  field
    Carrier : Set
    _≤_     : Carrier → Carrier → Set
    ≤-refl    : ∀ {x} → x ≤ x
    ≤-trans   : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    
    _∨_ : Carrier → Carrier → Maybe Carrier
    _∧_ : Carrier → Carrier → Maybe Carrier

    _≟-carrier_ : ∀ (x y : Carrier) → Dec (x ≡ y)

    _≤?_ : ∀ (x y : Carrier) → Dec (x ≤ y)
    
    -- ∨ 的基本性质
    ∨-defined : ∀ x y z → x ≤ z → y ≤ z → ∃[ w ] x ∨ y ≡ just w × w ≤ z
    ∨-upper-bound : ∀ x y z → x ∨ y ≡ just z → x ≤ z × y ≤ z
    ∨-least-upper-bound : ∀ x y z → x ∨ y ≡ just z → ∀ w → x ≤ w → y ≤ w → z ≤ w
    ∨-≤ : ∀ x y → x ≤ y → x ∨ y ≡ just y

    -- ∧ 的基本性质  
    ∧-defined : ∀ x y z → z ≤ x → z ≤ y → ∃[ w ] x ∧ y ≡ just w × z ≤ w
    ∧-lower-bound : ∀ x y z → x ∧ y ≡ just z → z ≤ x × z ≤ y
    ∧-greatest-lower-bound : ∀ x y z → x ∧ y ≡ just z → ∀ w → w ≤ x → w ≤ y → w ≤ z
    ∧-≤ : ∀ x y → x ≤ y → y ∧ x ≡ just x

    -- 交换律
    ∨-comm : ∀ x y → x ∨ y ≡ y ∨ x
    ∧-comm : ∀ x y → x ∧ y ≡ y ∧ x
    
    -- 结合律（当定义时）
    ∨-assoc : ∀ x y z → 
      (x ∨ y >>= λ xy → xy ∨ z) ≡ (y ∨ z >>= λ yz → x ∨ yz)
    ∧-assoc : ∀ x y z →
      (x ∧ y >>= λ xy → xy ∧ z) ≡ (y ∧ z >>= λ yz → x ∧ yz)
    
    -- -- 吸收律（当定义时）
    -- ∨-absorb : ∀ x y → x ∨ y ≡ just x → y ≤ x
    -- ∧-absorb : ∀ x y → x ∧ y ≡ just x → x ≤ y
    
    -- ⋎-absorbs-⋏ : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋎ (ℓ₁ ⋏ ℓ₂) ≡ ℓ₁
    -- ⋏-absorbs-⋎ : ∀ ℓ₁ ℓ₂ → ℓ₁ ⋏ (ℓ₁ ⋎ ℓ₂) ≡ ℓ₁


    -- 幂等律
    ∨-idem : ∀ x → x ∨ x ≡ just x
    ∧-idem : ∀ x → x ∧ x ≡ just x
    
    -- 与偏序的关系
    ∨-reflects-≤ : ∀ x y → x ∨ y ≡ just y → x ≤ y
    ∧-reflects-≤ : ∀ x y → x ∧ y ≡ just x → x ≤ y
    
    -- -- 分配律（对于格）
    -- ∨-distrib-∧ : ∀ x y z w →
    --   y ∧ z ≡ just w →
    --   x ∨ w ≡ just x → 
    --   ∃[ yz ] (x ∨ y ≡ just yz × x ∨ z ≡ just yz)
    -- ∧-distrib-∨ : ∀ x y z w →
    --   y ∧ z ≡ just w →
    --   x ∧ w ≡ just x →
    --   ∃[ yz ] (x ∧ y ≡ just yz × x ∧ z ≡ just yz)
    
    Constructor : Set
    arity : Constructor → ℕ
    variance : (f : Constructor) → Vec Variance (arity f)
    _≟-ctor_ : ∀ (f₁ f₂ : Constructor) → Dec (f₁ ≡ f₂)

    Kind : Set
    _≟-kind_ : ∀ (k₁ k₂ : Kind) → Dec (k₁ ≡ k₂)
    kinding : Carrier → Kind
    kinding-ctor : (f : Constructor) → Vec Kind (arity f) × Kind

    ∨-kinding-pres
      : ∀ (ℓ₁ ℓ₂ : Carrier) {ℓ}
      → let k = kinding ℓ₁ in
        kinding ℓ₂ ≡ k
      → ℓ₁ ∨ ℓ₂ ≡ just ℓ
      → kinding ℓ ≡ k

    ∧-kinding-pres
      : ∀ (ℓ₁ ℓ₂ : Carrier) {ℓ}
      → let k = kinding ℓ₁ in
        kinding ℓ₂ ≡ k
      → ℓ₁ ∧ ℓ₂ ≡ just ℓ
      → kinding ℓ ≡ k







-- 公开 API，用于上面的 Depends
module API {{𝓓 : Depends}} where
  open Depends 𝓓 public

  ∨-assoc-special : ∀ x y z u w a b →
    y ∨ z ≡ just u →
    x ∨ y ≡ just w →
    x ∨ u ≡ just b →
    w ∨ z ≡ just a →
    a ≡ b
  ∨-assoc-special x y z u w a b y∨z≡u x∨y≡w x∨u≡b w∨z≡a = 
    let
      y≤u = proj₁ (∨-upper-bound y z u y∨z≡u)
      z≤u = proj₂ (∨-upper-bound y z u y∨z≡u)
      x≤w = proj₁ (∨-upper-bound x y w x∨y≡w)
      y≤w = proj₂ (∨-upper-bound x y w x∨y≡w)
      x≤b = proj₁ (∨-upper-bound x u b x∨u≡b)
      u≤b = proj₂ (∨-upper-bound x u b x∨u≡b)
      w≤a = proj₁ (∨-upper-bound w z a w∨z≡a)
      z≤a = proj₂ (∨-upper-bound w z a w∨z≡a)
      y≤b = ≤-trans y≤u u≤b
      z≤b = ≤-trans z≤u u≤b
      w≤b = ∨-least-upper-bound x y w x∨y≡w b x≤b y≤b
      y≤a = ≤-trans y≤w w≤a
      u≤a = ∨-least-upper-bound y z u y∨z≡u a y≤a z≤a
      x≤a = ≤-trans x≤w w≤a
      a≤b = ∨-least-upper-bound w z a w∨z≡a b w≤b z≤b
      b≤a = ∨-least-upper-bound x u b x∨u≡b a x≤a u≤a
    in
    ≤-antisym a≤b b≤a
  
  ∨-assoc-contra-1 : ∀ x y z u w a →
    y ∨ z ≡ just u →
    x ∨ y ≡ just w →
    x ∨ u ≡ nothing →
    ¬ w ∨ z ≡ just a
  ∨-assoc-contra-1 x y z u w a y∨z≡u x∨y≡w x∨u≡nothing w∨z≡a =
    let
      (x≤w , y≤w) = ∨-upper-bound x y w x∨y≡w
      (w≤a , z≤a) = ∨-upper-bound w z a w∨z≡a
      (y≤u , z≤u) = ∨-upper-bound y z u y∨z≡u
      
      y≤a = ≤-trans y≤w w≤a
      u≤a = ∨-least-upper-bound y z u y∨z≡u a y≤a z≤a
      x≤a = ≤-trans x≤w w≤a
      
      (b , x∨u≡b , _) = ∨-defined x u a x≤a u≤a
    in
    case trans (sym x∨u≡b) x∨u≡nothing of λ ()
  
  ∨-assoc-contra-2 : ∀ x y z u w b →
    y ∨ z ≡ just u →
    x ∨ y ≡ just w →
    x ∨ u ≡ just b →
    ¬ w ∨ z ≡ nothing
  ∨-assoc-contra-2 x y z u w b y∨z≡u x∨y≡w x∨u≡b w∨z≡nothing =
    let
      (x≤w , y≤w) = ∨-upper-bound x y w x∨y≡w
      (x≤b , u≤b) = ∨-upper-bound x u b x∨u≡b
      (y≤u , z≤u) = ∨-upper-bound y z u y∨z≡u
      
      y≤b = ≤-trans y≤u u≤b
      z≤b = ≤-trans z≤u u≤b
      w≤b = ∨-least-upper-bound x y w x∨y≡w b x≤b y≤b
      
      (a , w∨z≡a , _) = ∨-defined w z b w≤b z≤b
    in
    case trans (sym w∨z≡a) w∨z≡nothing of λ ()
  
  ∨-assoc-contra-3 : ∀ x y z w x₁ →
    y ∨ z ≡ just w →
    x ∨ y ≡ nothing →
    ¬ x ∨ w ≡ just x₁
  ∨-assoc-contra-3 x y z w x₁ y∨z≡w x∨y≡nothing x∨w≡just-x₁ =
    let
      (y≤w , z≤w) = ∨-upper-bound y z w y∨z≡w
      (x≤x₁ , w≤x₁) = ∨-upper-bound x w x₁ x∨w≡just-x₁
      
      y≤x₁ = ≤-trans y≤w w≤x₁
      
      (xy , x∨y≡xy , _) = ∨-defined x y x₁ x≤x₁ y≤x₁
    in
    case trans (sym x∨y≡xy) x∨y≡nothing of λ ()
  
  ∨-assoc-contra-4 : ∀ x y z w x₁ →
    y ∨ z ≡ nothing →
    x ∨ y ≡ just w →
    ¬ w ∨ z ≡ just x₁
  ∨-assoc-contra-4 x y z w x₁ y∨z≡nothing x∨y≡w w∨z≡just-x₁ =
    let
      (x≤w , y≤w) = ∨-upper-bound x y w x∨y≡w
      (w≤x₁ , z≤x₁) = ∨-upper-bound w z x₁ w∨z≡just-x₁
      
      y≤x₁ = ≤-trans y≤w w≤x₁
      
      (u , y∨z≡u , _) = ∨-defined y z x₁ y≤x₁ z≤x₁
    in
    case trans (sym y∨z≡u) y∨z≡nothing of λ ()
  
  ∧-assoc-special : ∀ x y z u w a b →
    y ∧ z ≡ just u →
    x ∧ y ≡ just w →
    x ∧ u ≡ just b →
    w ∧ z ≡ just a →
    a ≡ b
  ∧-assoc-special x y z u w a b y∧z≡u x∧y≡w x∧u≡b w∧z≡a = 
    let
      u≤y = proj₁ (∧-lower-bound y z u y∧z≡u)
      u≤z = proj₂ (∧-lower-bound y z u y∧z≡u)
      w≤x = proj₁ (∧-lower-bound x y w x∧y≡w)
      w≤y = proj₂ (∧-lower-bound x y w x∧y≡w)
      b≤x = proj₁ (∧-lower-bound x u b x∧u≡b)
      b≤u = proj₂ (∧-lower-bound x u b x∧u≡b)
      a≤w = proj₁ (∧-lower-bound w z a w∧z≡a)
      a≤z = proj₂ (∧-lower-bound w z a w∧z≡a)
      b≤y = ≤-trans b≤u u≤y
      b≤z = ≤-trans b≤u u≤z
      b≤w = ∧-greatest-lower-bound x y w x∧y≡w b b≤x b≤y
      a≤y = ≤-trans a≤w w≤y
      a≤u = ∧-greatest-lower-bound y z u y∧z≡u a a≤y a≤z
      a≤x = ≤-trans a≤w w≤x
      b≤a = ∧-greatest-lower-bound w z a w∧z≡a b b≤w b≤z
      a≤b = ∧-greatest-lower-bound x u b x∧u≡b a a≤x a≤u
    in
    ≤-antisym a≤b b≤a
  
  ∧-assoc-contra-1 : ∀ x y z u w a →
    y ∧ z ≡ just u →
    x ∧ y ≡ just w →
    x ∧ u ≡ nothing →
    ¬ w ∧ z ≡ just a
  ∧-assoc-contra-1 x y z u w a y∧z≡u x∧y≡w x∧u≡nothing w∧z≡a =
    let
      (u≤y , u≤z) = ∧-lower-bound y z u y∧z≡u
      (w≤x , w≤y) = ∧-lower-bound x y w x∧y≡w
      (a≤w , a≤z) = ∧-lower-bound w z a w∧z≡a
      
      a≤y = ≤-trans a≤w w≤y
      a≤u = ∧-greatest-lower-bound y z u y∧z≡u a a≤y a≤z
      a≤x = ≤-trans a≤w w≤x
      
      (b , x∧u≡b , _) = ∧-defined x u a a≤x a≤u
    in
    case trans (sym x∧u≡b) x∧u≡nothing of λ ()
  
  ∧-assoc-contra-2 : ∀ x y z u w b →
    y ∧ z ≡ just u →
    x ∧ y ≡ just w →
    x ∧ u ≡ just b →
    ¬ w ∧ z ≡ nothing
  ∧-assoc-contra-2 x y z u w b y∧z≡u x∧y≡w x∧u≡b w∧z≡nothing = 
    let
      (u≤y , u≤z) = ∧-lower-bound y z u y∧z≡u
      (w≤x , w≤y) = ∧-lower-bound x y w x∧y≡w
      (b≤x , b≤u) = ∧-lower-bound x u b x∧u≡b
      
      b≤y = ≤-trans b≤u u≤y
      b≤z = ≤-trans b≤u u≤z
      b≤w = ∧-greatest-lower-bound x y w x∧y≡w b b≤x b≤y
      
      (a , w∧z≡a , _) = ∧-defined w z b b≤w b≤z
    in
    case trans (sym w∧z≡a) w∧z≡nothing of λ ()

  ∧-assoc-contra-3 : ∀ x y z w x₁ →
    y ∧ z ≡ just w →
    x ∧ y ≡ nothing →
    ¬ x ∧ w ≡ just x₁
  ∧-assoc-contra-3 x y z w x₁ y∧z≡w x∧y≡nothing x∧w≡just-x₁ = 
    let
      (w≤y , w≤z) = ∧-lower-bound y z w y∧z≡w
      (x₁≤x , x₁≤w) = ∧-lower-bound x w x₁ x∧w≡just-x₁
      
      x₁≤y = ≤-trans x₁≤w w≤y
      
      (xy , x∧y≡xy , _) = ∧-defined x y x₁ x₁≤x x₁≤y
    in
    case trans (sym x∧y≡xy) x∧y≡nothing of λ ()

  ∧-assoc-contra-4 : ∀ x y z w x₁ →
    y ∧ z ≡ nothing →
    x ∧ y ≡ just w →
    ¬ w ∧ z ≡ just x₁
  ∧-assoc-contra-4 x y z w x₁ y∧z≡nothing x∧y≡w w∧z≡just-x₁ = 
    let
      (w≤x , w≤y) = ∧-lower-bound x y w x∧y≡w
      (x₁≤w , x₁≤z) = ∧-lower-bound w z x₁ w∧z≡just-x₁
      
      x₁≤y = ≤-trans x₁≤w w≤y
      
      (u , y∧z≡u , _) = ∧-defined y z x₁ x₁≤y x₁≤z
    in
    case trans (sym y∧z≡u) y∧z≡nothing of λ ()

open API {{...}} public
