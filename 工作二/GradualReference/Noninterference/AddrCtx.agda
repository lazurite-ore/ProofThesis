-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; Σ-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹) hiding (_<_; _≤_; _≟_)
open import Data.Nat using (ℕ; suc; _≟_; _+_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≢; <⇒≤)
open import Data.Empty using (⊥-elim)
open import Data.List
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
-- open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; ≢-sym; refl; sym; trans)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Function using (case_of_; id)

open import Label.SecurityLattice
open import Common


module GradualReference.Noninterference.AddrCtx
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.Substitution

private
    variable n : ℕ

data AddrCtx : Set where
  A-∅ : AddrCtx
  A-eq : Addr → Addr → AddrCtx → AddrCtx
  A-l : Addr → AddrCtx → AddrCtx
  A-r : Addr → AddrCtx → AddrCtx  

infix 5 _∷ᴱ_
infix 5 _∷ᴸ_
infix 5 _∷ᴿ_

_∷ᴱ_ : Addr × Addr → AddrCtx → AddrCtx
(o₁ , o₂) ∷ᴱ A = A-eq o₁ o₂ A

_∷ᴸ_ : Addr → AddrCtx → AddrCtx
o ∷ᴸ A = A-l o A

_∷ᴿ_ : Addr → AddrCtx → AddrCtx
o ∷ᴿ A = A-r o A

infix 3 _∈ᴱ_
infix 3 _∈ᴸ_
infix 3 _∈ᴿ_

data _∈ᴱ_ : Addr × Addr → AddrCtx → Set where
  Hereᴱ
    : ∀ {o₁ o₂ A}
    ---------------------------------------------
    → (o₁ , o₂) ∈ᴱ A-eq o₁ o₂ A
  Thereᴱ-eq
    : ∀ {o₁ o₂ o₃ o₄ A}
    → o₁ < o₃
    → o₂ < o₄
    → (o₁ , o₂) ∈ᴱ A
    --------------------------------------------
    → (o₁ , o₂) ∈ᴱ A-eq o₃ o₄ A
  Thereᴱ-l
    : ∀ {o₁ o₂ o A}
    → o₁ < o
    → (o₁ , o₂) ∈ᴱ A
    --------------------------------------------
    → (o₁ , o₂) ∈ᴱ A-l o A
  Thereᴱ-r
    : ∀ {o₁ o₂ o A}
    → o₂ < o
    → (o₁ , o₂) ∈ᴱ A
    --------------------------------------------
    → (o₁ , o₂) ∈ᴱ A-r o A

data _∈ᴸ_ : Addr → AddrCtx → Set where
  Hereᴸ
    : ∀ {o A}
    ---------------------------------------------
    → o ∈ᴸ A-l o A
  Thereᴸ-eq
    : ∀ {o o₁ o₂ A}
    → o < o₁
    → o ∈ᴸ A
    --------------------------------------------
    → o ∈ᴸ A-eq o₁ o₂ A
  Thereᴸ-l
    : ∀ {o o' A}
    → o < o'
    → o ∈ᴸ A
    --------------------------------------------
    → o ∈ᴸ A-l o' A
  Thereᴸ-r
    : ∀ {o o' A}
    → o ∈ᴸ A
    --------------------------------------------
    → o ∈ᴸ A-r o' A
  
data _∈ᴿ_ : Addr → AddrCtx → Set where
  Hereᴿ
    : ∀ {o A}
    ---------------------------------------------
    → o ∈ᴿ A-r o A
  Thereᴿ-eq
    : ∀ {o o₁ o₂ A}
    → o < o₂
    → o ∈ᴿ A
    --------------------------------------------
    → o ∈ᴿ A-eq o₁ o₂ A
  Thereᴿ-l
    : ∀ {o o' A}
    → o ∈ᴿ A
    --------------------------------------------
    → o ∈ᴿ A-l o' A
  Thereᴿ-r
    : ∀ {o o' A}
    → o < o'
    → o ∈ᴿ A
    --------------------------------------------
    → o ∈ᴿ A-r o' A

AddrLargerThanCtxᴱ
  : (o₁ o₂ : Addr) (A : AddrCtx) → Set
AddrLargerThanCtxᴱ o₁ o₂ A
  = (∀ {o₁' o₂'}
    → (o₁' , o₂') ∈ᴱ A
    → o₁' < o₁ × o₂' < o₂)
  × (∀ {o}
    → o ∈ᴸ A
    → o < o₁)
  × (∀ {o}
    → o ∈ᴿ A
    → o < o₂)

AddrLargerThanCtxᴸ
  : (o : Addr) (A : AddrCtx) → Set
AddrLargerThanCtxᴸ o A
  = (∀ {o₁ o₂}
    → (o₁ , o₂) ∈ᴱ A
    → o₁ < o)
  × (∀ {o'}
    → o' ∈ᴸ A
    → o' < o)

AddrLargerThanCtxᴿ
  : (o : Addr) (A : AddrCtx) → Set
AddrLargerThanCtxᴿ o A
  = (∀ {o₁ o₂}
    → (o₁ , o₂) ∈ᴱ A
    → o₂ < o)
  × (∀ {o'}
    → o' ∈ᴿ A
    → o' < o)

infix 4 _⊆ᴬ_

record _⊆ᴬ_ (A₁ A₂ : AddrCtx) : Set where
  field
    ⊆ᴸ : ∀ {o₁}
       → o₁ ∈ᴸ A₁
       --------------------------
       → o₁ ∈ᴸ A₂
    ⊆ᴱ : ∀ {o₁ o₂}
       → (o₁ , o₂) ∈ᴱ A₁
       --------------------------
       → (o₁ , o₂) ∈ᴱ A₂
    ⊆ᴿ : ∀ {o₁}
       → o₁ ∈ᴿ A₁
       --------------------------
       → o₁ ∈ᴿ A₂

⊆ᴬ-refl : ∀ {A} → A ⊆ᴬ A
⊆ᴬ-refl = record {
    ⊆ᴸ = id;
    ⊆ᴱ = id;
    ⊆ᴿ = id
  }

⊆ᴬ-consᴱ
  : ∀ {o₁ o₂ A}
  → AddrLargerThanCtxᴱ o₁ o₂ A
  ------------------------------
  → A ⊆ᴬ (o₁ , o₂) ∷ᴱ A
⊆ᴬ-consᴱ {o₁} {o₂} {A-∅} larger = record {
    ⊆ᴸ = λ () ;
    ⊆ᴱ = λ () ;
    ⊆ᴿ = λ ()
  }
⊆ᴬ-consᴱ {o₁} {o₂} {A-eq x x₁ A} larger = record {
    ⊆ᴸ = λ {o₁ = o₃} z → Thereᴸ-eq (larger .proj₂ .proj₁ z) z ;
    ⊆ᴱ = λ {o₁ = o₃} {o₂ = o₄} z →
        Thereᴱ-eq (larger .proj₁ z .proj₁) (larger .proj₁ z .proj₂) z ;
    ⊆ᴿ = λ {o₁ = o₃} z → Thereᴿ-eq (larger .proj₂ .proj₂ z) z
  }
⊆ᴬ-consᴱ {o₁} {o₂} {A-l x A} larger = record {
    ⊆ᴸ = λ {o₁ = o₃} z → Thereᴸ-eq (larger .proj₂ .proj₁ z) z ;
    ⊆ᴱ = λ {o₁ = o₃} {o₂ = o₄} z →
        Thereᴱ-eq (larger .proj₁ z .proj₁) (larger .proj₁ z .proj₂) z ;
    ⊆ᴿ = λ {o₁ = o₃} z → Thereᴿ-eq (larger .proj₂ .proj₂ z) z
  }
⊆ᴬ-consᴱ {o₁} {o₂} {A-r x A} larger = record {
    ⊆ᴸ = λ {o₁ = o₃} z → Thereᴸ-eq (larger .proj₂ .proj₁ z) z ;
    ⊆ᴱ = λ {o₁ = o₃} {o₂ = o₄} z →
        Thereᴱ-eq (larger .proj₁ z .proj₁) (larger .proj₁ z .proj₂) z ;
    ⊆ᴿ = λ {o₁ = o₃} z → Thereᴿ-eq (larger .proj₂ .proj₂ z) z
  }

⊆ᴬ-consᴸ
  : ∀ {o A}
  → AddrLargerThanCtxᴸ o A
  ------------------------------
  → A ⊆ᴬ o ∷ᴸ A
⊆ᴬ-consᴸ {o} {A = A-∅} larger = record {
    ⊆ᴸ = λ () ;
    ⊆ᴱ = λ () ;
    ⊆ᴿ = λ ()
  }
⊆ᴬ-consᴸ {o} {A = A-eq x x₁ A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-l (larger .proj₂ z) z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-l (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → Thereᴿ-l
  }
⊆ᴬ-consᴸ {o} {A = A-l x A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-l (larger .proj₂ z) z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-l (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → Thereᴿ-l
  }
⊆ᴬ-consᴸ {o} {A = A-r x A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-l (larger .proj₂ z) z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-l (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → Thereᴿ-l
  }

⊆ᴬ-consᴿ
  : ∀ {o A}
  → AddrLargerThanCtxᴿ o A
  ------------------------------
  → A ⊆ᴬ o ∷ᴿ A
⊆ᴬ-consᴿ {o} {A = A-∅} larger = record {
    ⊆ᴸ = λ () ;
    ⊆ᴱ = λ () ;
    ⊆ᴿ = λ ()
  }
⊆ᴬ-consᴿ {o} {A = A-eq x x₁ A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-r z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-r (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → λ z → Thereᴿ-r (larger .proj₂ z) z
  }
⊆ᴬ-consᴿ {o} {A = A-l x A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-r z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-r (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → λ z → Thereᴿ-r (larger .proj₂ z) z
  }
⊆ᴬ-consᴿ {o} {A = A-r x A} larger = record {
    ⊆ᴸ = λ {o₁} z → Thereᴸ-r z ;
    ⊆ᴱ = λ {o₁} {o₂} z → Thereᴱ-r (larger .proj₁ z) z ;
    ⊆ᴿ = λ {o₁} → λ z → Thereᴿ-r (larger .proj₂ z) z
  }

⊆ᴬ-applyᴸ = _⊆ᴬ_.⊆ᴸ
⊆ᴬ-applyᴱ = _⊆ᴬ_.⊆ᴱ
⊆ᴬ-applyᴿ = _⊆ᴬ_.⊆ᴿ

⊆ᴬ-trans
  : ∀ {A₁ A₂ A₃}
  → A₁ ⊆ᴬ A₂
  → A₂ ⊆ᴬ A₃
  ------------
  → A₁ ⊆ᴬ A₃
⊆ᴬ-trans ⊆A ⊆A' = record {
    ⊆ᴸ = λ {o₁} z → ⊆ᴬ-applyᴸ ⊆A' (⊆ᴬ-applyᴸ ⊆A z) ;
    ⊆ᴱ = λ {o₁} {o₂} z → ⊆ᴬ-applyᴱ ⊆A' (⊆ᴬ-applyᴱ ⊆A z) ;
    ⊆ᴿ = λ {o₁} z → ⊆ᴬ-applyᴿ ⊆A' (⊆ᴬ-applyᴿ ⊆A z)
  }
