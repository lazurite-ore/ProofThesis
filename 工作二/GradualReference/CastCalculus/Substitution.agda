open import Data.List
open import Data.Maybe
open import Data.Fin using (Fin; punchOut; punchIn; _≟_) renaming (zero to fzero; suc to fsuc)
-- open import Data.Bool renaming (Bool to 𝔹; _≟_ to _≟ᵇ_) hidding (_≤_)
open import Data.Nat using (ℕ; suc; _<_; s≤s; z≤n; _+_)
open import Data.Nat.Properties hiding (_≟_)
open import Data.Product using (∃-syntax; _,_; _×_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Common
open import Label.SecurityLattice

module GradualReference.CastCalculus.Substitution {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import GradualReference.CastCalculus.Syntax

private
  variable
    n : ℕ

lift : Term n → Var (suc n) → Term (suc n)

liftRawValue : RawValue n → Var (suc n) → RawValue (suc n)
liftRawValue r-unit x = r-unit
liftRawValue (r-bool b) x = r-bool b
liftRawValue (r-ptr o g cin cout) x = r-ptr o g cin cout
liftRawValue (r-lam c T t carg cret) x = r-lam c T (lift t (fsuc x)) carg cret

liftValue : Value n → Var (suc n) → Value (suc n)
liftValue (r of p) x = liftRawValue r x of p

lift (tm-var y) x = tm-var (punchIn x y)
lift (tm-val v) x = tm-val (liftValue v x)
lift (tm-app t s) x = tm-app (lift t x) (lift s x)
lift (tm-binary t op s) x = tm-binary (lift t x) op (lift s x)
lift (tm-if t s₁ s₂) x = tm-if (lift t x) (lift s₁ x) (lift s₂ x)
lift (tm-ref T t P) x = tm-ref T (lift t x) P
lift (tm-deref t) x = tm-deref (lift t x)
lift (tm-assign t s P) x = tm-assign (lift t x) (lift s x) P
lift (tm-cast t 𝐜) x = tm-cast (lift t x) 𝐜
-- lift (tm-cast-pc c t) x = tm-cast-pc c (lift t x)
lift (tm-let t s) x = tm-let (lift t x) (lift s (fsuc x))
-- lift (tm-prot p t) x = tm-prot p (lift t x)
-- lift (tm-error err) x = tm-error err

_[_≔_] : Term (suc n) → Var (suc n) → Term n → Term n
tm-var y [ x ≔ v ] with x ≟ y
... | yes x≡y = v
... | no x̸≡y = tm-var (punchOut {i = x} {j = y} x̸≡y) --λ { x≡y → x̸≡y x≡y})
tm-val (r-unit of p) [ x ≔ v ] = tm-val (r-unit of p)
tm-val (r-bool b of p) [ x ≔ v ] = tm-val (r-bool b of p)
tm-val (r-ptr o g cin cout of p) [ x ≔ v ] = tm-val (r-ptr o g cin cout of p)
tm-val (r-lam c T t carg cret of p) [ x ≔ v ] = tm-val (r-lam c T (t [ fsuc x ≔ lift v fzero ]) carg cret of p) 
tm-app t s [ x ≔ v ] = tm-app (t [ x ≔ v ]) (s [ x ≔ v ])
tm-binary t op s [ x ≔ v ] = tm-binary (t [ x ≔ v ]) op (s [ x ≔ v ])
tm-if t s₁ s₂ [ x ≔ v ] = tm-if (t [ x ≔ v ]) (s₁ [ x ≔ v ]) (s₂ [ x ≔ v ])
tm-ref T t P [ x ≔ v ] = tm-ref T (t [ x ≔ v ]) P
tm-deref t [ x ≔ v ] = tm-deref (t [ x ≔ v ])
tm-assign t s P [ x ≔ v ] = tm-assign (t [ x ≔ v ]) (s [ x ≔ v ]) P
tm-cast t 𝐜 [ x ≔ v ] = tm-cast (t [ x ≔ v ]) 𝐜
-- tm-cast-pc c t [ x ≔ v ] = tm-cast-pc c (t [ x ≔ v ])
tm-let t s [ x ≔ v ] = tm-let (t [ x ≔ v ]) (s [ fsuc x ≔ lift v fzero ])
-- tm-prot p t [ x ≔ v ] = tm-prot p (t [ x ≔ v ])
-- tm-error err [ x ≔ v ] = tm-error err