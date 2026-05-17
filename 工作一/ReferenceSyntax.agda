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


module ReferenceSyntax where

open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import OpenElement {{reference-impl}}

pattern Int′ = prim ReferenceDependImpl.ReferencePrim.Int
pattern Float′ = prim ReferenceDependImpl.ReferencePrim.Float
pattern Unit′ = prim ReferenceDependImpl.ReferencePrim.Unit
pattern _⇨′_ a b = ctor ReferenceDependImpl.ReferenceCtor.Func (a ∷ b ∷ [])
pattern Ref′⟨_∥_⟩ a b = ctor ReferenceDependImpl.ReferenceCtor.Ref (a ∷ b ∷ [])

pattern TInt = primᵒ ReferenceDependImpl.ReferencePrim.Int
pattern TFloat = primᵒ ReferenceDependImpl.ReferencePrim.Float
pattern TUnit = primᵒ ReferenceDependImpl.ReferencePrim.Unit
pattern _⇨_ a b = ctorᵒ ReferenceDependImpl.ReferenceCtor.Func (a ∷ b ∷ [])
pattern TRef⟨_∥_⟩ a b = ctorᵒ ReferenceDependImpl.ReferenceCtor.Ref (a ∷ b ∷ [])
  
pattern PInt = primᵖ ReferenceDependImpl.ReferencePrim.Int
pattern PFloat = primᵖ ReferenceDependImpl.ReferencePrim.Float
pattern PUnit = primᵖ ReferenceDependImpl.ReferencePrim.Unit
pattern _⇨ᵖ_ a b = ctorᵖ ReferenceDependImpl.ReferenceCtor.Func (a ∷ b ∷ [])
pattern PRef⟨_∥_⟩ a b = ctorᵖ ReferenceDependImpl.ReferenceCtor.Ref (a ∷ b ∷ [])


data Op : Set where
  op-add : Op
  -- op-mul : Op

private
  variable
    n : ℕ

data Term : ℕ → Set where
  tm-int    : ℤ → Term n
  tm-float  : Float → Term n
  tm-unit   : Term n
  tm-lam    : OpenElement → Term (suc n) → Term n
  tm-ptr    : ℕ → Term n
  tm-var    : Fin n → Term n
  tm-app    : Term n → Term n → Term n
  tm-ref    : Term n → Term n
  tm-deref  : Term n → Term n
  tm-assign : Term n → Term n → Term n
  tm-cast   : Term n → PPair → Term n
  tm-error  : Term n

data IsBaseValue : Term 0 → Set where
  bv-int    : ∀ (z : ℤ) → IsBaseValue (tm-int z)
  bv-float  : ∀ (f : Float) → IsBaseValue (tm-float f)
  bv-unit   : IsBaseValue tm-unit
  bv-ptr    : ∀ o → IsBaseValue (tm-ptr o)
  bv-lam    : ∀ T (t : Term 1) → IsBaseValue (tm-lam T t)

data IsValue : Term 0 → Set where
  v-base : ∀ {t} → IsBaseValue t → IsValue t
  v-cast : ∀ {t} → IsBaseValue t → (p : PPair) → IsValue (tm-cast t p)



-- 提升项中所有变量的索引
lift : Term n → Fin (suc n) → Term (suc n)
lift (tm-int z) x = tm-int z
lift (tm-float f) x = tm-float f
lift tm-unit x = tm-unit
lift (tm-lam T t) x = tm-lam T (lift t (fsuc x))  -- 在λ抽象中，x要增加1
lift (tm-ptr o) x = tm-ptr o
lift (tm-var y) x = tm-var (punchIn x y)  -- 简洁的punchIn操作
lift (tm-app t1 t2) x = tm-app (lift t1 x) (lift t2 x)
-- lift (tm-binary t1 op t2) x = tm-binary (lift t1 x) op (lift t2 x)
lift (tm-ref t) x = tm-ref (lift t x)
lift (tm-deref t) x = tm-deref (lift t x)
lift (tm-assign t1 t2) x = tm-assign (lift t1 x) (lift t2 x)
lift (tm-cast t p) x = tm-cast (lift t x) p
lift (tm-error) x = tm-error

infix 6 _[_≔_]

-- 替换项中的变量
_[_≔_] : Term (suc n) → Fin (suc n) → Term n → Term n
(tm-int z) [ x ≔ v ] = tm-int z
(tm-float f) [ x ≔ v ] = tm-float f
tm-unit [ x ≔ v ] = tm-unit
(tm-lam T t) [ x ≔ v ] = tm-lam T (t [ fsuc x ≔ lift v fzero ])  -- x增加1，v需要提升
(tm-ptr o) [ x ≔ v ] = tm-ptr o
(tm-var y) [ x ≔ v ] with x ≟f y
... | yes x≡y = v  -- 匹配到要替换的变量
... | no x≢y = tm-var (punchOut x≢y)  -- 简洁的punchOut操作
(tm-app t1 t2) [ x ≔ v ] = tm-app (t1 [ x ≔ v ]) (t2 [ x ≔ v ])
-- (tm-binary t1 op t2) [ x ≔ v ] = tm-binary (t1 [ x ≔ v ]) op (t2 [ x ≔ v ])
(tm-ref t) [ x ≔ v ] = tm-ref (t [ x ≔ v ])
(tm-deref t) [ x ≔ v ] = tm-deref (t [ x ≔ v ])
(tm-assign t1 t2) [ x ≔ v ] = tm-assign (t1 [ x ≔ v ]) (t2 [ x ≔ v ])
(tm-cast t p) [ x ≔ v ] = tm-cast (t [ x ≔ v ]) p
(tm-error) [ x ≔ v ] = tm-error


-- 表达式上下文（只针对 Term 0）
data EContext : Set where
  ec-hole        : EContext
  ec-app-l    : EContext → Term 0 → EContext
  ec-app-r    : (t : Term 0) → IsValue t → EContext → EContext
  -- ec-binary-l : EContext → Op → Term 0 → EContext
  -- ec-binary-r : (t : Term 0) → IsValue t → Op → EContext → EContext
  ec-ref      : EContext → EContext
  ec-deref    : EContext → EContext
  ec-assign-l : EContext → Term 0 → EContext
  ec-assign-r : (t : Term 0) → IsValue t → EContext → EContext
  ec-cast     : EContext → PPair → EContext

-- 将 Term 0 填入上下文
plug : EContext → Term 0 → Term 0
plug ec-hole t = t
plug (ec-app-l E s) t = tm-app (plug E t) s
plug (ec-app-r s v E) t = tm-app s (plug E t)
-- plug (ec-binary-l E op s) t = tm-binary (plug E t) op s
-- plug (ec-binary-r s v op E) t = tm-binary s op (plug E t)
plug (ec-ref E) t = tm-ref (plug E t)
plug (ec-deref E) t = tm-deref (plug E t)
plug (ec-assign-l E s) t = tm-assign (plug E t) s
plug (ec-assign-r s v E) t = tm-assign s (plug E t)
plug (ec-cast E p) t = tm-cast (plug E t) p
