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
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common


module GradualReference.Noninterference.ObservedEquiv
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
open import GradualReference.Noninterference.AddrCtx

private
    variable n : ℕ

-- AddrCtx = List (Addr × Addr)

-- infix 3 _∈ᴬ_

-- data _∈ᴬ_ : Addr × Addr → AddrCtx → Set where
--   Hereᴬ
--     : ∀ {o₁ o₂ A}
--     --------------------------------------
--     → (o₁ , o₂) ∈ᴬ ((o₁ , o₂) ∷ A)
--   Thereᴬ
--     : ∀ {o₁ o₂ o₃ o₄ A}
--     → o₁ < o₃
--     → o₂ < o₄
--     → (o₁ , o₂) ∈ᴬ A
--     --------------------------------------
--     → (o₁ , o₂) ∈ᴬ ((o₃ , o₄) ∷ A)

-- AddrLargerThanCtx
--   : (o₁ o₂ : Addr) (A : AddrCtx) → Set
-- AddrLargerThanCtx o₁ o₂ A
--   = ∀ {o₁' o₂'}
--     → (o₁' , o₂') ∈ᴬ A
--     → o₁' < o₁ × o₂' < o₂

-- infix 4 _⊆ᴬ_

-- _⊆ᴬ_ : AddrCtx → AddrCtx → Set
-- A₁ ⊆ᴬ A₂
--   = ∀ {o₁ o₂}
--   → (o₁ , o₂) ∈ᴬ A₁
--   --------------------------
--   → (o₁ , o₂) ∈ᴬ A₂

-- ⊆ᴬ-refl : ∀ {A} → A ⊆ᴬ A
-- ⊆ᴬ-refl o∈A = o∈A

-- ⊆ᴬ-cons
--   : ∀ {o₁ o₂ A}
--   → AddrLargerThanCtx o₁ o₂ A
--   ------------------------------
--   → A ⊆ᴬ (o₁ , o₂) ∷ A
-- ⊆ᴬ-cons {o₁} {o₂} larger o∈A
--   = let <₁ , <₂ = larger o∈A in
--     Thereᴬ <₁ <₂ o∈A

-- ⊆ᴬ-trans
--   : ∀ {A₁ A₂ A₃}
--   → A₁ ⊆ᴬ A₂
--   → A₂ ⊆ᴬ A₃
--   ------------
--   → A₁ ⊆ᴬ A₃
-- ⊆ᴬ-trans ⊆A ⊆A' o∈A = ⊆A' (⊆A o∈A)

-- data _⊆ᴬ_ : AddrCtx → AddrCtx → Set where
--   ⊆ᴬ-refl : ∀ {A} → A ⊆ᴬ A
--   ⊆ᴬ-cons
--     : ∀ {o₁ o₂ A}
--     → AddrLargerThanCtx o₁ o₂ A
--     ------------------------------
--     → A ⊆ᴬ (o₁ , o₂) ∷ A

-- ⊆ᴬ-apply
--   : ∀ {A A'}
--   → A ⊆ᴬ A'
--   → ∀ {o₁ o₂}
--   → (o₁ , o₂) ∈ᴬ A
--   ---------------------------
--   → (o₁ , o₂) ∈ᴬ A'
-- ⊆ᴬ-apply ⊆ᴬ-refl o∈A = o∈A
-- ⊆ᴬ-apply (⊆ᴬ-cons x) o∈A = {!   !}


-- Σ₁ ⊆ Σ₂ =
--   ∀ {o T}
--   → o ⦂ T ∈ Σ₁
--   --------------------------
--   → o ⦂ T ∈ Σ₂

-- ⊆-refl : ∀ {Σ} → Σ ⊆ Σ
-- ⊆-refl o∈Σ = o∈Σ

-- ⊆-trans
--   : ∀ {Σ₁ Σ₂ Σ₃}
--   → Σ₁ ⊆ Σ₂
--   → Σ₂ ⊆ Σ₃
--   ------------
--   → Σ₁ ⊆ Σ₃
-- ⊆-trans Σ₁⊆Σ₂ Σ₂⊆Σ₃ o∈Σ₁ = Σ₂⊆Σ₃ (Σ₁⊆Σ₂ o∈Σ₁)

-- AddrCtx = List (Addr × Addr)

-- infix 3 _∈ᴬ_

-- data _∈ᴬ_ : Addr × Addr → AddrCtx → Set where
--   Hereᴬ
--     : ∀ {o₁ o₂ A}
--     --------------------------------------
--     → (o₁ , o₂) ∈ᴬ ((o₁ , o₂) ∷ A)
--   Thereᴬ
--     : ∀ {o₁ o₂ o₃ o₄ A}
--     → o₁ < o₃
--     → o₂ < o₄
--     → (o₁ , o₂) ∈ᴬ A
--     --------------------------------------
--     → (o₁ , o₂) ∈ᴬ ((o₃ , o₄) ∷ A)

-- AddrLargerThanCtx
--   : (o₁ o₂ : Addr) (A : AddrCtx) → Set
-- AddrLargerThanCtx o₁ o₂ A
--   = ∀ {o₁' o₂'}
--     → (o₁' , o₂') ∈ᴬ A
--     → o₁' < o₁ × o₂' < o₂

-- infix 4 _⊆ᴬ_

-- _⊆ᴬ_ : AddrCtx → AddrCtx → Set
-- A₁ ⊆ᴬ A₂
--   = ∀ {o₁ o₂}
--   → (o₁ , o₂) ∈ᴬ A₁
--   --------------------------
--   → (o₁ , o₂) ∈ᴬ A₂

-- ⊆ᴬ-refl : ∀ {A} → A ⊆ᴬ A
-- ⊆ᴬ-refl o∈A = o∈A

-- ⊆ᴬ-cons
--   : ∀ {o₁ o₂ A}
--   → AddrLargerThanCtx o₁ o₂ A
--   ------------------------------
--   → A ⊆ᴬ (o₁ , o₂) ∷ A
-- ⊆ᴬ-cons {o₁} {o₂} larger o∈A
--   = let <₁ , <₂ = larger o∈A in
--     Thereᴬ <₁ <₂ o∈A

-- ⊆ᴬ-trans
--   : ∀ {A₁ A₂ A₃}
--   → A₁ ⊆ᴬ A₂
--   → A₂ ⊆ᴬ A₃
--   ------------
--   → A₁ ⊆ᴬ A₃
-- ⊆ᴬ-trans ⊆A ⊆A' o∈A = ⊆A' (⊆A o∈A)

infix 4 _≈[_]≈ᵖ_⦂_

data _≈[_]≈ᵖ_⦂_ : PLabel → Label → PLabel → GLabel → Set where
  
  ≈-low
    : ∀ {ℓₒ p g}
    → ⌊ p ⌋ ≼ ℓₒ
    → ⌊ p ⌋ ≼ ℓₒ
    → ⊢ p ⦂ g
    ---------------------------
    → p ≈[ ℓₒ ]≈ᵖ p ⦂ g
  
  ≈-high
    : ∀ {ℓₒ p₁ p₂ g}
    → ⌊ p₁ ⌋ ⋠ ℓₒ
    → ⌊ p₂ ⌋ ⋠ ℓₒ
    → ⊢ p₁ ⦂ g
    → ⊢ p₂ ⦂ g
    ---------------------------
    → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  
infix 4 _∣_∣_⨾_∣_⊢_≈[_]≈_⦂_
infix 4 _∣_∣_⨾_⊢_≈[_]≈ᵛ_⦂_
infix 4 _∣_∣_⨾_⊢_≈[_]≈ʳ_⦂_

data _∣_∣_⨾_∣_⊢_≈[_]≈_⦂_ : AddrCtx → Context n → HeapContext → HeapContext → GLabel → Term n → Label → Term n → Type → Set


data _∣_∣_⨾_⊢_≈[_]≈ʳ_⦂_ : AddrCtx → Context n → HeapContext → HeapContext → RawValue n → Label → RawValue n → RawType → Set where
  ≈-unit
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ}
    ----------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r-unit {n} ≈[ ℓₒ ]≈ʳ r-unit {n} ⦂ Unit
  
  ≈-bool
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ b}
    -------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r-bool {n} b ≈[ ℓₒ ]≈ʳ r-bool {n} b ⦂ Bool

  ≈-ptr-low
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ o₁ o₂ R g T cin cout}
    → (o₁ , o₂) ∈ᴱ A
    → o₁ ⦂ R ofᵀ g ∈ Σ₁
    → o₂ ⦂ R ofᵀ g ∈ Σ₂
    → ⊢𝐜 cin ⦂ T ⇒ R ofᵀ g
    → ⊢𝐜 cout ⦂ R ofᵀ g ⇒ T
    ---------------------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r-ptr {n} o₁ g cin cout ≈[ ℓₒ ]≈ʳ r-ptr {n} o₂ g cin cout ⦂ Ref T
  
  ≈-ptr-high
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ o₁ o₂ R g T cin cout}
    → o₁ ∈ᴸ A
    → o₂ ∈ᴿ A
    → o₁ ⦂ R ofᵀ g ∈ Σ₁
    → o₂ ⦂ R ofᵀ g ∈ Σ₂
    → ⊢𝐜 cin ⦂ T ⇒ R ofᵀ g
    → ⊢𝐜 cout ⦂ R ofᵀ g ⇒ T
    ---------------------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r-ptr {n} o₁ g cin cout ≈[ ℓₒ ]≈ʳ r-ptr {n} o₂ g cin cout ⦂ Ref T
  
  ≈-lam
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ c carg cret T T' S S' gc gc'} {t₁ t₂ : Term (suc n)}
    → A ∣ Γ ⸴ S ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
    → ⊢𝐜 carg ⦂ S' ⇒ S
    → ⊢ c ⦂ gc' ⇒ gc
    → ⊢𝐜 cret ⦂ T ⇒ T'
    --------------------------------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r-lam c S t₁ carg cret ≈[ ℓₒ ]≈ʳ r-lam c S t₂ carg cret ⦂ S' -[ gc' ]→ T'
  

data _∣_∣_⨾_⊢_≈[_]≈ᵛ_⦂_ : AddrCtx → Context n → HeapContext → HeapContext → Value n → Label → Value n → Type → Set where
  
  ≈-val-low
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ p g R} {r₁ r₂ : RawValue n}
    → ⌊ p ⌋ ≼ ℓₒ
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
    → ⊢ p ⦂ g
    ------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of p ≈[ ℓₒ ]≈ᵛ r₂ of p ⦂ R ofᵀ g

  ≈-val-high
    : ∀ {A Γ Σ₁ Σ₂ ℓₒ p₁ p₂ g R} {r₁ r₂ : RawValue n}
    → ⌊ p₁ ⌋ ⋠ ℓₒ
    → ⌊ p₂ ⌋ ⋠ ℓₒ
    → Γ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r₁ of p₁) ⦂ R ofᵀ g
    → Γ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r₂ of p₂) ⦂ R ofᵀ g
    -----------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of p₁ ≈[ ℓₒ ]≈ᵛ r₂ of p₂ ⦂ R ofᵀ g

data _∣_∣_⨾_∣_⊢_≈[_]≈_⦂_ where
  ≈-var
    : ∀ {A Γ Σ₁ Σ₂ gc ℓₒ T} {x : Var n}
    → Γ ∋ x ⦂ T
    --------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-var x ≈[ ℓₒ ]≈ tm-var x ⦂ T
  
  ≈-val
    : ∀ {A Γ Σ₁ Σ₂ gc ℓₒ T} {v₁ v₂ : Value n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
    -----------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-val v₁ ≈[ ℓₒ ]≈ tm-val v₂ ⦂ T
  
  ≈-app
    : ∀ {A Γ Σ₁ Σ₂ gc g ℓₒ T S} {t₁ t₂ s₁ s₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ S -[ gc ̃⋎ g ]→ T ofᵀ g
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ S
    ------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-app t₁ s₁ ≈[ ℓₒ ]≈ tm-app t₂ s₂ ⦂ joinTG T g
  
  ≈-binary
    : ∀ {A Γ Σ₁ Σ₂ gc g g' ℓₒ op} {t₁ t₂ s₁ s₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ Bool ofᵀ g
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ Bool ofᵀ g'
    ----------------------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-binary t₁ op s₁ ≈[ ℓₒ ]≈ tm-binary t₂ op s₂ ⦂ Bool ofᵀ g ̃⋎ g'
  
  ≈-if
    : ∀ {A Γ Σ₁ Σ₂ gc g ℓₒ S} {t₁ t₂ s₁ s₁' s₂ s₂' : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ Bool ofᵀ g
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc  ̃⋎ g ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ S
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc  ̃⋎ g ⊢ s₁' ≈[ ℓₒ ]≈ s₂' ⦂ S 
    -----------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-if t₁ s₁ s₁' ≈[ ℓₒ ]≈ tm-if t₂ s₂ s₂' ⦂ joinTG S g 
  
  ≈-ref
    : ∀ {A Γ Σ₁ Σ₂ gc g ℓₒ R P} {t₁ t₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ R ofᵀ g
    → gc ≾ g
    → let T = R ofᵀ g in
    ---------------------------------------------------------------------------------
      A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-ref T t₁ P ≈[ ℓₒ ]≈ tm-ref T t₂ P ⦂ Ref T ofᵀ l ⊥
  
  ≈-deref
    : ∀ {A Γ Σ₁ Σ₂ gc g ℓₒ T} {t₁ t₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ Ref T ofᵀ g
    -------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-deref t₁ ≈[ ℓₒ ]≈ tm-deref t₂ ⦂ joinTG T g
  
  ≈-assign
    : ∀ {A Γ Σ₁ Σ₂ gc g g' ℓₒ P R} {t₁ t₂ s₁ s₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ Ref (R ofᵀ g') ofᵀ g
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ (R ofᵀ g')
    → gc ≾ g'
    → g ≾ g'
    -------------------------------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-assign t₁ s₁ P ≈[ ℓₒ ]≈ tm-assign t₂ s₂ P ⦂ Unit ofᵀ l ⊥
  
  ≈-cast
    : ∀ {A Γ Σ₁ Σ₂ gc ℓₒ 𝐜 T S} {t₁ t₂ : Term n}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
    → ⊢𝐜 𝐜 ⦂ T ⇒ S
    ---------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-cast t₁ 𝐜 ≈[ ℓₒ ]≈ tm-cast t₂ 𝐜 ⦂ S
  
  ≈-let
    : ∀ {A Γ Σ₁ Σ₂ gc ℓₒ T S} {t₁ t₂ : Term n} {s₁ s₂}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
    → A ∣ Γ ⸴ T ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ S
    -----------------------------------------------------------------
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ tm-let t₁ s₁ ≈[ ℓₒ ]≈ tm-let t₂ s₂ ⦂ S



≈-relax-A
  : ∀ {A A' Γ Σ₁ Σ₂ gc ℓₒ T} {t₁ t₂ : Term n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  → A ⊆ᴬ A'
  ------------------------------------------------------------
  → A' ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T

≈ʳ-relax-A
  : ∀ {A A' Γ Σ₁ Σ₂ ℓₒ R} {r₁ r₂ : RawValue n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
  → A ⊆ᴬ A'
  -------------------------------------------------------
  → A' ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
≈ʳ-relax-A ≈-unit ⊆A = ≈-unit
≈ʳ-relax-A ≈-bool ⊆A = ≈-bool
≈ʳ-relax-A (≈-ptr-low o∈A o₁∈Σ₁ o₂∈Σ₂ ⊢in ⊢out) ⊆A
  = ≈-ptr-low (⊆ᴬ-applyᴱ ⊆A o∈A) o₁∈Σ₁ o₂∈Σ₂ ⊢in ⊢out
≈ʳ-relax-A (≈-ptr-high o₁∈A o₂∈A o₁∈Σ₁ o₂∈Σ₂ ⊢in ⊢out) ⊆A
  = ≈-ptr-high (⊆ᴬ-applyᴸ ⊆A o₁∈A) (⊆ᴬ-applyᴿ ⊆A o₂∈A) o₁∈Σ₁ o₂∈Σ₂ ⊢in ⊢out
≈ʳ-relax-A (≈-lam ≈t x₁ x₂ x₃) ⊆A
  = ≈-lam (≈-relax-A ≈t ⊆A) x₁ x₂ x₃

≈ᵛ-relax-A
  : ∀ {A A' Γ Σ₁ Σ₂ ℓₒ T} {v₁ v₂ : Value n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  → A ⊆ᴬ A'
  -----------------------------------------------------
  → A' ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵛ-relax-A (≈-val-low x ≈r x₂) ⊆A = ≈-val-low x (≈ʳ-relax-A ≈r ⊆A) x₂
≈ᵛ-relax-A (≈-val-high x x₁ x₂ x₃) ⊆A = ≈-val-high x x₁ x₂ x₃

≈-relax-A (≈-var x) ⊆A = ≈-var x
≈-relax-A (≈-val ≈v) ⊆A = ≈-val (≈ᵛ-relax-A ≈v ⊆A)
≈-relax-A (≈-app ≈t ≈t₁) ⊆A = ≈-app (≈-relax-A ≈t ⊆A) (≈-relax-A ≈t₁ ⊆A)
≈-relax-A (≈-binary ≈t ≈t₁) ⊆A = ≈-binary (≈-relax-A ≈t ⊆A) (≈-relax-A ≈t₁ ⊆A)
≈-relax-A (≈-if ≈t ≈t₁ ≈t₂) ⊆A = ≈-if (≈-relax-A ≈t ⊆A) (≈-relax-A ≈t₁ ⊆A) (≈-relax-A ≈t₂ ⊆A)
≈-relax-A (≈-ref ≈t x) ⊆A = ≈-ref (≈-relax-A ≈t ⊆A) x
≈-relax-A (≈-deref ≈t) ⊆A = ≈-deref (≈-relax-A ≈t ⊆A)
≈-relax-A (≈-assign ≈t ≈t₁ x x₁) ⊆A = ≈-assign (≈-relax-A ≈t ⊆A) (≈-relax-A ≈t₁ ⊆A) x x₁
≈-relax-A (≈-cast ≈t x) ⊆A = ≈-cast (≈-relax-A ≈t ⊆A) x
≈-relax-A (≈-let ≈t ≈t₁) ⊆A = ≈-let (≈-relax-A ≈t ⊆A) (≈-relax-A ≈t₁ ⊆A)

≈t→⊢t
  : ∀ {A Γ Σ₁ Σ₂ gc ℓₒ T} {t₁ t₂ : Term n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  --------------------------------------------
  → Γ ⨾ Σ₁ ⨾ gc ⊢ t₁ ⦂ T × Γ ⨾ Σ₂ ⨾ gc ⊢ t₂ ⦂ T

≈v→⊢v
  : ∀ {A Γ Σ₁ Σ₂ ℓₒ T} {v₁ v₂ : Value n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  -----------------------------------------------------------
  → Γ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val v₁ ⦂ T × Γ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val v₂ ⦂ T
≈v→⊢v (≈-val-low x ≈-unit x₂) = t-unit x₂ , t-unit x₂
≈v→⊢v (≈-val-low x ≈-bool x₂) = t-bool x₂ , t-bool x₂
≈v→⊢v (≈-val-low _ (≈-ptr-low x x₁ x₃ x₄ x₅) x₂)
  = t-ptr x₁ x₄ x₅ x₂ , t-ptr x₃ x₄ x₅ x₂
≈v→⊢v (≈-val-low _ (≈-ptr-high o₁∈A o₂∈A x₁ x₃ x₄ x₅) x₂)
  = t-ptr x₁ x₄ x₅ x₂ , t-ptr x₃ x₄ x₅ x₂
≈v→⊢v (≈-val-low x (≈-lam ≈t x₄ x₅ x₆) ⊢p)
  with ≈t→⊢t ≈t
... | ⊢t₁ , ⊢t₂
  = t-lam ⊢t₁ x₄ x₅ x₆ ⊢p , t-lam ⊢t₂ x₄ x₅ x₆ ⊢p
≈v→⊢v (≈-val-high x x₁ x₂ x₃) = x₂ , x₃

≈t→⊢t (≈-var x) = t-var x , t-var x
≈t→⊢t (≈-val ≈v)
  with ≈v→⊢v ≈v
... | ⊢v₁ , ⊢v₂
  = ⊢value-any-gc ⊢v₁ , ⊢value-any-gc ⊢v₂
≈t→⊢t (≈-app ≈t ≈t₁)
  with ≈t→⊢t ≈t | ≈t→⊢t ≈t₁
... | x , x₁ | x₂ , x₃
  = t-app x x₂ , t-app x₁ x₃
≈t→⊢t (≈-binary ≈t ≈t₁)
  with ≈t→⊢t ≈t | ≈t→⊢t ≈t₁
... | x , x₁ | x₂ , x₃
  = t-binary x x₂ , t-binary x₁ x₃
≈t→⊢t (≈-if ≈t ≈t₁ ≈t₂)
  with ≈t→⊢t ≈t | ≈t→⊢t ≈t₁ | ≈t→⊢t ≈t₂
... | x , x₁ | x₂ , x₃ | x₄ , x₅
  = t-if x x₂ x₄ , t-if x₁ x₃ x₅
≈t→⊢t (≈-ref ≈t ≾g)
  with ≈t→⊢t ≈t
... | x , x₁
  = t-ref x ≾g , t-ref x₁ ≾g
≈t→⊢t (≈-deref ≈t)
  with ≈t→⊢t ≈t
... | x , x₁
  = t-deref x , t-deref x₁
≈t→⊢t (≈-assign ≈t ≈t₁ x₄ x₅)
  with ≈t→⊢t ≈t | ≈t→⊢t ≈t₁
... | x , x₁ | x₂ , x₃
  = t-assign x x₂ x₄ x₅ , t-assign x₁ x₃ x₄ x₅
≈t→⊢t (≈-cast ≈t ⊢𝐜)
  with ≈t→⊢t ≈t
... | x , x₁
  = t-cast x ⊢𝐜 , t-cast x₁ ⊢𝐜
≈t→⊢t (≈-let ≈t ≈t₁)
  with ≈t→⊢t ≈t | ≈t→⊢t ≈t₁
... | x , x₁ | x₂ , x₃
  = t-let x x₂ , t-let x₁ x₃

≈-relax-Σ
  : ∀ {A Γ Σ₁ Σ₁' Σ₂ Σ₂' gc ℓₒ T} {t₁ t₂ : Term n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  → Σ₁ ⊆ Σ₁'
  → Σ₂ ⊆ Σ₂'
  ------------------------------------------------------------
  → A ∣ Γ ∣ Σ₁' ⨾ Σ₂' ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T

≈ʳ-relax-Σ
  : ∀ {A Γ Σ₁ Σ₁' Σ₂ Σ₂' ℓₒ R} {r₁ r₂ : RawValue n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
  → Σ₁ ⊆ Σ₁'
  → Σ₂ ⊆ Σ₂'
  -------------------------------------------------------
  → A ∣ Γ ∣ Σ₁' ⨾ Σ₂' ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
≈ʳ-relax-Σ ≈-unit ⊆Σ₁ ⊆Σ₂ = ≈-unit
≈ʳ-relax-Σ ≈-bool ⊆Σ₁ ⊆Σ₂ = ≈-bool
≈ʳ-relax-Σ (≈-ptr-low x₅ x x₁ x₂ x₃) ⊆Σ₁ ⊆Σ₂ = ≈-ptr-low x₅ (⊆Σ₁ x) (⊆Σ₂ x₁) x₂ x₃
≈ʳ-relax-Σ (≈-ptr-high o₁∈A o₂∈A x x₁ x₂ x₃) ⊆Σ₁ ⊆Σ₂ = ≈-ptr-high o₁∈A o₂∈A (⊆Σ₁ x) (⊆Σ₂ x₁) x₂ x₃
≈ʳ-relax-Σ (≈-lam x x₁ x₂ x₃) ⊆Σ₁ ⊆Σ₂ = ≈-lam (≈-relax-Σ x ⊆Σ₁ ⊆Σ₂) x₁ x₂ x₃

≈ᵛ-relax-Σ
  : ∀ {A Γ Σ₁ Σ₁' Σ₂ Σ₂' ℓₒ T} {v₁ v₂ : Value n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  → Σ₁ ⊆ Σ₁'
  → Σ₂ ⊆ Σ₂'
  -------------------------------------------------------
  → A ∣ Γ ∣ Σ₁' ⨾ Σ₂' ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
≈ᵛ-relax-Σ (≈-val-low x ≈r x₂) ⊆Σ₁ ⊆Σ₂ = ≈-val-low x (≈ʳ-relax-Σ ≈r ⊆Σ₁ ⊆Σ₂) x₂
≈ᵛ-relax-Σ (≈-val-high x x₁ x₂ x₃) ⊆Σ₁ ⊆Σ₂ = ≈-val-high x x₁ (relax-Σ x₂ ⊆Σ₁) (relax-Σ x₃ ⊆Σ₂)

≈-relax-Σ (≈-var x) ⊆Σ₁ ⊆Σ₂ = ≈-var x
≈-relax-Σ (≈-val ≈v) ⊆Σ₁ ⊆Σ₂ = ≈-val (≈ᵛ-relax-Σ ≈v ⊆Σ₁ ⊆Σ₂)
≈-relax-Σ (≈-app ≈t ≈t₁) ⊆Σ₁ ⊆Σ₂ = ≈-app (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₁ ⊆Σ₁ ⊆Σ₂)
≈-relax-Σ (≈-binary ≈t ≈t₁) ⊆Σ₁ ⊆Σ₂ = ≈-binary (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₁ ⊆Σ₁ ⊆Σ₂)
≈-relax-Σ (≈-if ≈t ≈t₁ ≈t₂) ⊆Σ₁ ⊆Σ₂ = ≈-if (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₁ ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₂ ⊆Σ₁ ⊆Σ₂)
≈-relax-Σ (≈-ref ≈t x) ⊆Σ₁ ⊆Σ₂ = ≈-ref (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) x
≈-relax-Σ (≈-deref ≈t) ⊆Σ₁ ⊆Σ₂ = ≈-deref (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂)
≈-relax-Σ (≈-assign ≈t ≈t₁ x x₁) ⊆Σ₁ ⊆Σ₂ = ≈-assign (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₁ ⊆Σ₁ ⊆Σ₂) x x₁
≈-relax-Σ (≈-cast ≈t x) ⊆Σ₁ ⊆Σ₂ = ≈-cast (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) x
≈-relax-Σ (≈-let ≈t ≈t₁) ⊆Σ₁ ⊆Σ₂ = ≈-let (≈-relax-Σ ≈t ⊆Σ₁ ⊆Σ₂) (≈-relax-Σ ≈t₁ ⊆Σ₁ ⊆Σ₂)


≈-weakening
  : ∀ {Γ : Context n} {A Σ₁ Σ₂ gc ℓₒ x T S} {t₁ t₂}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  ---------------------------------------------------------------
  → A ∣ liftΓ Γ x S ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ lift t₁ x ≈[ ℓₒ ]≈ lift t₂ x ⦂ T
≈-weakening (≈-var x) = ≈-var (⊢weakening-var x)
≈-weakening (≈-val (≈-val-low x ≈-unit x₂)) = ≈-val (≈-val-low x ≈-unit x₂)
≈-weakening (≈-val (≈-val-low x ≈-bool x₂)) = ≈-val (≈-val-low x ≈-bool x₂)
≈-weakening (≈-val (≈-val-low x (≈-ptr-low x₇ x₁ x₃ x₄ x₅) x₂)) = ≈-val (≈-val-low x (≈-ptr-low x₇ x₁ x₃ x₄ x₅) x₂)
≈-weakening (≈-val (≈-val-low x (≈-ptr-high o₁∈A o₂∈A x₁ x₃ x₄ x₅) x₂)) = ≈-val (≈-val-low x (≈-ptr-high o₁∈A o₂∈A x₁ x₃ x₄ x₅) x₂)
≈-weakening (≈-val (≈-val-low x (≈-lam x₁ x₃ x₄ x₅) x₂)) = ≈-val (≈-val-low x (≈-lam (≈-weakening x₁) x₃ x₄ x₅) x₂)
≈-weakening (≈-val (≈-val-high x x₁ x₂ x₃)) = ≈-val (≈-val-high x x₁ (⊢weakening x₂) (⊢weakening x₃))
≈-weakening (≈-app ≈t ≈t₁) = ≈-app (≈-weakening ≈t) (≈-weakening ≈t₁)
≈-weakening (≈-binary ≈t ≈t₁) = ≈-binary (≈-weakening ≈t) (≈-weakening ≈t₁)
≈-weakening (≈-if ≈t ≈t₁ ≈t₂) = ≈-if (≈-weakening ≈t) (≈-weakening ≈t₁) (≈-weakening ≈t₂)
≈-weakening (≈-ref ≈t x) = ≈-ref (≈-weakening ≈t) x
≈-weakening (≈-deref ≈t) = ≈-deref (≈-weakening ≈t)
≈-weakening (≈-assign ≈t ≈t₁ x x₁) = ≈-assign (≈-weakening ≈t) (≈-weakening ≈t₁) x x₁
≈-weakening (≈-cast ≈t x) = ≈-cast (≈-weakening ≈t) x
≈-weakening (≈-let ≈t ≈t₁) = ≈-let (≈-weakening ≈t) (≈-weakening ≈t₁)

open import Data.Vec using (here; there)
open import Data.Fin renaming (_≟_ to _≟ᶠ_)

≈-subst-preserv
  : ∀ {Γ : Context n} {A Σ₁ Σ₂ gc ℓₒ x T S} {t₁ t₂} {v₁ v₂}
  → A ∣ liftΓ Γ x S ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ S
  ------------------------------------------------------------------------------------------
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ [ x ≔ tm-val v₁ ] ≈[ ℓₒ ]≈ t₂ [ x ≔ tm-val v₂ ] ⦂ T
≈-subst-preserv {x = fzero} (≈-var {x = .fzero} here) ≈v = ≈-val ≈v
≈-subst-preserv {x = fzero} (≈-var {x = .(fsuc _)} (there y∈Γ)) ≈v = ≈-var y∈Γ
≈-subst-preserv {Γ = T Data.Vec.∷ Γ} {x = fsuc x} (≈-var {x = fzero} here) ≈v = ≈-var here
≈-subst-preserv {Γ = T Data.Vec.∷ Γ} {x = fsuc x} (≈-var {x = fsuc y} (there y∈Γ)) ≈v
  with x ≟ᶠ y
... | yes eq rewrite eq | ∋-lift-refl y∈Γ = ≈-val ≈v
... | no ne = ≈-var (there (subst-neq x y y∈Γ _))
≈-subst-preserv (≈-val (≈-val-high x x₁ (t-bool x₂) (t-bool x₃))) ≈v'
  = ≈-val (≈-val-high x x₁ (t-bool x₂) (t-bool x₃))
≈-subst-preserv (≈-val (≈-val-high x x₁ (t-unit x₂) (t-unit x₃))) ≈v'
  = ≈-val (≈-val-high x x₁ (t-unit x₂) (t-unit x₃))
≈-subst-preserv (≈-val (≈-val-high x x₁ (t-ptr x₂ x₈ x₉ x₁₀) (t-ptr x₃ x₄ x₅ x₆))) ≈v'
  = ≈-val (≈-val-high x x₁ (t-ptr x₂ x₈ x₉ x₁₀) (t-ptr x₃ x₄ x₅ x₆))
≈-subst-preserv (≈-val (≈-val-high x x₁ (t-lam x₂ x₈ x₉ x₁₀ x₁₁) (t-lam x₃ x₄ x₅ x₆ x₇))) ≈v'
  using (⊢v₁ , ⊢v₂) ← ≈v→⊢v ≈v'
  = ≈-val (≈-val-high x x₁ (t-lam (⊢subst-preserv x₂ (⊢weakening (⊢value-any-gc ⊢v₁))) x₈ x₉ x₁₀ x₁₁) (t-lam (⊢subst-preserv x₃ (⊢weakening (⊢value-any-gc ⊢v₂))) x₄ x₅ x₆ x₇))
≈-subst-preserv (≈-val (≈-val-low x ≈-unit x₂)) ≈v' = ≈-val (≈-val-low x ≈-unit x₂)
≈-subst-preserv (≈-val (≈-val-low x ≈-bool x₂)) ≈v' = ≈-val (≈-val-low x ≈-bool x₂)
≈-subst-preserv (≈-val (≈-val-low x (≈-ptr-low x₁ x₃ x₄ x₅ x₆) x₂)) ≈v'
  = ≈-val (≈-val-low x (≈-ptr-low x₁ x₃ x₄ x₅ x₆) x₂)
≈-subst-preserv (≈-val (≈-val-low x (≈-ptr-high o₁∈A o₂∈A x₃ x₄ x₅ x₆) x₂)) ≈v'
  = ≈-val (≈-val-low x (≈-ptr-high o₁∈A o₂∈A x₃ x₄ x₅ x₆) x₂)
≈-subst-preserv {gc = gc} (≈-val (≈-val-low x (≈-lam {S = S} x₁ x₃ x₄ x₅) x₂)) ≈v'
  with ≈-weakening {gc = gc} {x = fzero} {S = S} (≈-val ≈v')
... | ≈-val ≈v'
  = ≈-val (≈-val-low x (≈-lam (≈-subst-preserv x₁ ≈v')x₃ x₄ x₅) x₂)
≈-subst-preserv (≈-app ≈t ≈t₁) ≈v = ≈-app (≈-subst-preserv ≈t ≈v) (≈-subst-preserv ≈t₁ ≈v)
≈-subst-preserv (≈-binary ≈t ≈t₁) ≈v = ≈-binary (≈-subst-preserv ≈t ≈v) (≈-subst-preserv ≈t₁ ≈v)
≈-subst-preserv (≈-if ≈t ≈t₁ ≈t₂) ≈v = ≈-if (≈-subst-preserv ≈t ≈v) (≈-subst-preserv ≈t₁ ≈v) (≈-subst-preserv ≈t₂ ≈v)
≈-subst-preserv (≈-ref ≈t x) ≈v = ≈-ref (≈-subst-preserv ≈t ≈v) x
≈-subst-preserv (≈-deref ≈t) ≈v = ≈-deref (≈-subst-preserv ≈t ≈v)
≈-subst-preserv (≈-assign ≈t ≈t₁ x x₁) ≈v = ≈-assign (≈-subst-preserv ≈t ≈v) (≈-subst-preserv ≈t₁ ≈v) x x₁
≈-subst-preserv (≈-cast ≈t x) ≈v = ≈-cast (≈-subst-preserv ≈t ≈v) x
≈-subst-preserv {gc = gc} (≈-let {T = T} ≈t ≈t₁) ≈v
  with ≈-weakening {gc = gc} {x = fzero} {S = T} (≈-val ≈v)
... | ≈-val ≈v'
  = ≈-let (≈-subst-preserv ≈t ≈v) (≈-subst-preserv ≈t₁ ≈v')

≈p→⊢p
  : ∀ {p₁ p₂ ℓₒ g}
  → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  ---------------------------
  → ⊢ p₁ ⦂ g × ⊢ p₂ ⦂ g
≈p→⊢p (≈-low x x₁ x₂) = x₂ , x₂
≈p→⊢p (≈-high x x₁ x₂ x₃) = x₂ , x₃

private
  ≈v→≈p'
    : ∀ {Γ : Context n} {A Σ₁ Σ₂ ℓₒ v₁ v₂ T r₁ r₂ R p₁ p₂ g}
    → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
    → v₁ ≡ r₁ of p₁
    → v₂ ≡ r₂ of p₂
    → T ≡ R ofᵀ g
    ---------------------------------------------------------
    → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  ≈v→≈p' (≈-val-low x x₁ x₂) refl refl refl = ≈-low x x x₂
  ≈v→≈p' (≈-val-high x x₁ x₂ x₃) refl refl refl = ≈-high x x₁ (⊢value⇒⊢p x₂) (⊢value⇒⊢p x₃)

≈v→≈p
  : ∀ {Γ : Context n} {A Σ₁ Σ₂ ℓₒ r₁ r₂ R p₁ p₂ g}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of p₁ ≈[ ℓₒ ]≈ᵛ r₂ of p₂ ⦂ R ofᵀ g
  ---------------------------------------------------------
  → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
≈v→≈p ≈v = ≈v→≈p' ≈v refl refl refl

≈ᵖ-⊔
  : ∀ {p₁ p₂ p₃ p₄ ℓₒ g g'}
  → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  → p₃ ≈[ ℓₒ ]≈ᵖ p₄ ⦂ g'
  ----------------------------------------
  → p₁ ⊔ p₃ ≈[ ℓₒ ]≈ᵖ p₂ ⊔ p₄ ⦂ g  ̃⋎ g'
≈ᵖ-⊔ {p₁} {.p₁} {p₃} {.p₃} (≈-low x x₁ x₂) (≈-low x₃ x₄ x₅)
  = ≈-low (⊔-≼-rev {p₁} {p₃} x x₃) (⊔-≼-rev {p₁} {p₃} x x₃) (⊢-⊔-̃⋎ x₂ x₅)
≈ᵖ-⊔ {p₁} {.p₁} {p₃} {p₄} (≈-low x x₁ x₂) (≈-high x₃ x₄ x₅ x₆)
  = ≈-high (keep-⌊p⌋-⊔-¬≼-r {p₁} {p₃} x₃) (keep-⌊p⌋-⊔-¬≼-r {p₁} {p₄} x₄) (⊢-⊔-̃⋎ x₂ x₅) (⊢-⊔-̃⋎ x₂ x₆)
≈ᵖ-⊔ {p₁} {p₂} {p₃} {.p₃} (≈-high x x₁ x₂ x₃) (≈-low x₄ x₅ x₆)
  = ≈-high (keep-⌊p⌋-⊔-¬≼ {p₁} {p₃} x) (keep-⌊p⌋-⊔-¬≼ {p₂} {p₃} x₁) (⊢-⊔-̃⋎ x₂ x₆) (⊢-⊔-̃⋎ x₃ x₆)
≈ᵖ-⊔ {p₁} {p₂} {p₃} {p₄} (≈-high x x₁ x₂ x₃) (≈-high x₄ x₅ x₆ x₇)
  = ≈-high (keep-⌊p⌋-⊔-¬≼ {p₁} {p₃} x) (keep-⌊p⌋-⊔-¬≼ {p₂} {p₄} x₁) (⊢-⊔-̃⋎ x₂ x₆) (⊢-⊔-̃⋎ x₃ x₇)

≈ᵖ-refl
  : ∀ {ℓₒ p g}
  → ⊢ p ⦂ g
  ---------------------------
  → p ≈[ ℓₒ ]≈ᵖ p ⦂ g
≈ᵖ-refl {ℓₒ} {p} ⊢p with ≼-dec ⌊ p ⌋ ℓₒ
... | yes le = ≈-low le le ⊢p
... | no ge = ≈-high ge ge ⊢p ⊢p

≈ᵖ-cast
  : ∀ {ℓₒ p₁ p₂ p₁' p₂' c g g'}
  → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  → ⊢ c ⦂ g ⇒ g'
  → p₁ 〈 c 〉c⇒ p₁'
  → p₂ 〈 c 〉c⇒ p₂'
  ---------------------------
  → p₁' ≈[ ℓₒ ]≈ᵖ p₂' ⦂ g'
≈ᵖ-cast (≈-low x x₁ x₂) t-c⋆ 〈〉c⇒-⋆ 〈〉c⇒-⋆ = ≈-low x x₁ ⊢𝓅
≈ᵖ-cast (≈-low x x₁ x₂) (t-cp x₃ x₄ x₅) (〈〉c⇒-p-p x₆) (〈〉c⇒-p-p x₇) = ≈ᵖ-refl x₅
≈ᵖ-cast (≈-high x x₁ x₂ x₃) ⊢c p₁⇒ p₂⇒ = ≈-high (⋠-trans-r x (p⇒p'→≼ ⊢c p₁⇒)) (⋠-trans-r x₁ (p⇒p'→≼ ⊢c p₂⇒)) (⊢p⇒p'-pres ⊢c p₁⇒) (⊢p⇒p'-pres ⊢c p₂⇒)

≈ᵛ-joinVP
  : ∀ {A Γ Σ₁ Σ₂ ℓₒ T p₁ p₂ g} {v₁ v₂ : Value n}
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  → p₁ ≈[ ℓₒ ]≈ᵖ p₂ ⦂ g
  ---------------------------------------------------------------------
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ joinVP v₁ p₁ ≈[ ℓₒ ]≈ᵛ joinVP v₂ p₂ ⦂ joinTG T g
≈ᵛ-joinVP {p₁ = p₁} {p₂ = .p₁} (≈-val-low {p = p} x x₁ x₂) (≈-low x₃ x₄ x₅)
  = ≈-val-low (⊔-≼-rev {p} {p₁} x x₃) x₁ (⊢-⊔-̃⋎ x₂ x₅)
≈ᵛ-joinVP {p₁ = p₁} {p₂ = p₂} ≈v@(≈-val-low {p = p} x x₁ x₂) (≈-high x₃ x₄ x₅ x₆)
  with ≈v→⊢v ≈v
... | ⊢v₁ , ⊢v₂
  = ≈-val-high (keep-⌊p⌋-⊔-¬≼-r {p} {p₁} x₃) (keep-⌊p⌋-⊔-¬≼-r {p} {p₂} x₄) (⊢value⊔p ⊢v₁ x₅) (⊢value⊔p ⊢v₂ x₆)
≈ᵛ-joinVP {Γ = Γ} {Σ₁} {Σ₂} {ℓₒ = ℓₒ} {p₁ = p₁} {p₂ = p₂} ≈v@(≈-val-high {p₁ = p₃} {p₂ = p₄} {g} {R = R} {r₁ = r₁} {r₂} x x₁ x₂ x₃) (≈-high {g = g'} x₄ x₅ x₆ x₇)
  = let (⊢v₁ , ⊢v₂) = hole in
    ≈-val-high (keep-⌊p⌋-⊔-¬≼ {p₃} {p₁} x) (keep-⌊p⌋-⊔-¬≼ {p₄} {p₂} x₁) ⊢v₁ ⊢v₂
  where
    hole
      : Γ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r₁ of (p₃ ⊔ p₁)) ⦂ R ofᵀ (g  ̃⋎ g')
      × Γ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r₂ of (p₄ ⊔ p₂)) ⦂ R ofᵀ (g  ̃⋎ g')
    hole with ≈v→⊢v ≈v
    ... | ⊢v₁ , ⊢v₂ = ⊢joinVP ⊢v₁ x₆ , ⊢joinVP ⊢v₂ x₇
≈ᵛ-joinVP {Γ = Γ} {Σ₁} {Σ₂} {ℓₒ = ℓₒ} {p₁ = p₁} {p₂ = p₂} ≈v@(≈-val-high {p₁ = p₃} {p₂ = p₄} {g} {R = R} {r₁ = r₁} {r₂} x x₁ x₂ x₃) (≈-low {g = g'} x₄ x₅ x₆)
  = let (⊢v₁ , ⊢v₂) = hole in
    ≈-val-high (keep-⌊p⌋-⊔-¬≼ {p₃} {p₁} x) (keep-⌊p⌋-⊔-¬≼ {p₄} {p₂} x₁) ⊢v₁ ⊢v₂
  where
    hole
      : Γ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r₁ of (p₃ ⊔ p₁)) ⦂ R ofᵀ (g  ̃⋎ g')
      × Γ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r₂ of (p₄ ⊔ p₂)) ⦂ R ofᵀ (g  ̃⋎ g')
    hole with ≈v→⊢v ≈v
    ... | ⊢v₁ , ⊢v₂ = ⊢joinVP ⊢v₁ x₆ , ⊢joinVP ⊢v₂ x₆

≈ᵛ-joinVP-high
  : ∀ {A Γ Σ₁ Σ₂ ℓₒ T p₁ p₂ g} {v₁ v₂ : Value n}
  → Γ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val v₁ ⦂ T
  → Γ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val v₂ ⦂ T
  → ⌊ p₁ ⌋ ⋠ ℓₒ
  → ⌊ p₂ ⌋ ⋠ ℓₒ
  → ⊢ p₁ ⦂ g
  → ⊢ p₂ ⦂ g
  ---------------------------------------------------------------------
  → A ∣ Γ ∣ Σ₁ ⨾ Σ₂ ⊢ joinVP v₁ p₁ ≈[ ℓₒ ]≈ᵛ joinVP v₂ p₂ ⦂ joinTG T g
≈ᵛ-joinVP-high {T = _ ofᵀ _} {p₁ = p₁} {p₂ = p₂} {v₁ = _ of p₃} {v₂ = _ of p₄} ⊢v₁ ⊢v₂ p₁⋠ℓ p₂⋠ℓ ⊢p₁ ⊢p₂
  = ≈-val-high (keep-⌊p⌋-⊔-¬≼-r {p₃} {p₁} p₁⋠ℓ) (keep-⌊p⌋-⊔-¬≼-r {p₄} {p₂} p₂⋠ℓ) (⊢value⊔p ⊢v₁ ⊢p₁) (⊢value⊔p ⊢v₂ ⊢p₂)
