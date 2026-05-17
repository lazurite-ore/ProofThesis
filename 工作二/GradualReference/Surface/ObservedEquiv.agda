open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Maybe using (just)
open import Data.Product using (_×_; proj₁; proj₂; ∃-syntax; _,_)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

open import Label.SecurityLattice
open import Common

module GradualReference.Surface.ObservedEquiv {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import GradualReference.Surface.Syntax
open import GradualReference.Surface.Typing
open import GradualReference.Noninterference.ObservedEquiv


private
  variable n : ℕ


infix 4 _⨾_⊢_≈[_]s≈_⦂_

data _⨾_⊢_≈[_]s≈_⦂_ : Context n → GLabel → STerm n → Label → STerm n → Type → Set where

  ≈-unit
    : ∀ {ℓₒ} {gc ℓ} {Γ : Context n}
    → ℓ ≼ ℓₒ
    --------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-unit ℓ ≈[ ℓₒ ]s≈ stm-unit ℓ ⦂ Unit ofᵀ l ℓ

  ≈-bool
    : ∀ {ℓₒ Γ gc b ℓ}
    → ℓ ≼ ℓₒ
    --------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-bool {n} b ℓ ≈[ ℓₒ ]s≈ stm-bool b ℓ ⦂ Bool ofᵀ l ℓ
  
  ≈-lam
    : ∀ {ℓₒ gc gc' T S t t' ℓ P} {Γ : Context n}
    → ℓ ≼ ℓₒ
    → Γ ⸴ T ⨾ gc' ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ S
    ---------------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-lam {n} gc' T t ℓ P ≈[ ℓₒ ]s≈ stm-lam {n} gc' T t' ℓ P ⦂ T -[ gc' ]→ S ofᵀ l ℓ
  
  ≈-unit-opaque
    : ∀ {ℓₒ ℓ gc} {Γ : Context n}
    → ¬ (ℓ ≼ ℓₒ)
    -----------------------------------------------
    → Γ ⨾ gc ⊢ stm-unit {n} ℓ ≈[ ℓₒ ]s≈ stm-unit ℓ ⦂ Unit ofᵀ l ℓ

  ≈-bool-opauqe
    : ∀ {ℓₒ gc b b' ℓ} {Γ : Context n}
    → ¬ (ℓ ≼ ℓₒ)
    -------------------------------------------------
    → Γ ⨾ gc ⊢ stm-bool {n} b ℓ ≈[ ℓₒ ]s≈ stm-bool b' ℓ ⦂ Bool ofᵀ l ℓ
  
  ≈-lam-opauqe
    : ∀ {ℓₒ gc gc' T S t t' ℓ P} {Γ : Context n}
    → ¬ (ℓ ≼ ℓₒ)
    → Γ ⨾ gc ⊢ stm-lam {n} gc' T t ℓ P ⦂ (T -[ gc' ]→ S) ofᵀ l ℓ
    → Γ ⨾ gc ⊢ stm-lam {n} gc' T t' ℓ P ⦂ (T -[ gc' ]→ S) ofᵀ l ℓ
    ------------------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-lam {n} gc' T t ℓ P ≈[ ℓₒ ]s≈ stm-lam {n} gc' T t' ℓ P ⦂ T -[ gc' ]→ S ofᵀ l ℓ
  
  ≈-var
    : ∀ {ℓₒ} {x gc T} {Γ : Context n}
    → Γ ∋ x ⦂ T
    ----------------------------------------------
    → Γ ⨾ gc ⊢ stm-var x ≈[ ℓₒ ]s≈ stm-var x ⦂ T
  
  ≈-app
    : ∀ {ℓₒ} {t t' s s' : STerm n} {T S S' gc gc' g P} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ S' -[ gc' ]→ T ofᵀ g
    → Γ ⨾ gc ⊢ s ≈[ ℓₒ ]s≈ s' ⦂ S
    → S ≾ᵀ S'
    → g ≾ gc'
    → gc ≾ gc'
    -------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-app t s P ≈[ ℓₒ ]s≈ stm-app t' s' P ⦂ joinTG T g
  
  ≈-binary
    : ∀ {ℓₒ} {t t' s s' : STerm n} {op gc g g'} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ Bool ofᵀ g
    → Γ ⨾ gc ⊢ s ≈[ ℓₒ ]s≈ s' ⦂ Bool ofᵀ g'
    -----------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-binary t op s ≈[ ℓₒ ]s≈ stm-binary t' op s' ⦂ Bool ofᵀ (g ̃⋎ g')
  
  ≈-if
    : ∀ {ℓₒ} {t s₁ s₂ t' s₁' s₂' : STerm n} {gc g S S₁ S₂ P} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ Bool ofᵀ g
    → Γ ⨾ gc  ̃⋎ g ⊢ s₁ ≈[ ℓₒ ]s≈ s₁' ⦂ S₁
    → Γ ⨾ gc  ̃⋎ g ⊢ s₂ ≈[ ℓₒ ]s≈ s₂' ⦂ S₂
    → S₁ ⋎ᵀ S₂ ≡ just S
    ----------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-if t s₁ s₂ P ≈[ ℓₒ ]s≈ stm-if t' s₁' s₂' P ⦂ joinTG S g
  
  ≈-ref
    : ∀ {ℓₒ} {t t' : STerm n} {Γ gc R g P}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ R ofᵀ g
    → gc ≾ g
    -----------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-ref t P ≈[ ℓₒ ]s≈ stm-ref t' P ⦂ Ref (R ofᵀ g) ofᵀ l ⊥
  
  ≈-deref
    : ∀ {ℓₒ} {t t' g gc T} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ Ref T ofᵀ g
    --------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-deref t ≈[ ℓₒ ]s≈ stm-deref t' ⦂ joinTG T g

  ≈-assign
    : ∀ {ℓₒ} {t t' s s' : STerm n} {gc g g' R S P} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ Ref (R ofᵀ g) ofᵀ g'
    → Γ ⨾ gc ⊢ s ≈[ ℓₒ ]s≈ s' ⦂ S
    → S ≾ᵀ R ofᵀ g
    → g' ≾ g
    → gc ≾ g
    ------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-assign t s P ≈[ ℓₒ ]s≈ stm-assign t' s' P ⦂ Unit ofᵀ l ⊥
  
  ≈-anno
    : ∀ {ℓₒ} {t t' : STerm n} {gc S T P} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ S
    → S ≾ᵀ T
    -------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-anno t T P ≈[ ℓₒ ]s≈ stm-anno t' T P ⦂ T
  
  ≈-let
    : ∀ {ℓₒ} {t t' : STerm n} {s s' T S gc} {Γ : Context n}
    → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ T
    → Γ ⸴ T ⨾ gc ⊢ s ≈[ ℓₒ ]s≈ s' ⦂ S
    -------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-let t s ≈[ ℓₒ ]s≈ stm-let t' s' ⦂ S

surface≈t→⊢t
  : ∀ {ℓₒ Γ gc} {t t' : STerm n} {T}
  → Γ ⨾ gc ⊢ t ≈[ ℓₒ ]s≈ t' ⦂ T
  -----------------------------------
  → Γ ⨾ gc ⊢ t ⦂ T × Γ ⨾ gc ⊢ t' ⦂ T
surface≈t→⊢t (≈-unit x) = st-unit , st-unit
surface≈t→⊢t (≈-bool x) = st-bool , st-bool
surface≈t→⊢t (≈-lam x ≈t) = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in st-lam ⊢t , st-lam ⊢t'
surface≈t→⊢t (≈-unit-opaque x) = st-unit , st-unit
surface≈t→⊢t (≈-bool-opauqe x) = st-bool , st-bool
surface≈t→⊢t (≈-lam-opauqe x x₁ x₂) = x₁ , x₂
surface≈t→⊢t (≈-var x) = st-var x , st-var x
surface≈t→⊢t (≈-app ≈t ≈t₁ x x₁ x₂)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    let ⊢s , ⊢s' = surface≈t→⊢t ≈t₁ in
    st-app ⊢t ⊢s x x₁ x₂ , st-app ⊢t' ⊢s' x x₁ x₂
surface≈t→⊢t (≈-binary ≈t ≈t₁)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    let ⊢s , ⊢s' = surface≈t→⊢t ≈t₁ in
    st-binary ⊢t ⊢s , st-binary ⊢t' ⊢s'
surface≈t→⊢t (≈-if ≈t ≈t₁ ≈t₂ x)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    let ⊢s₁ , ⊢s₁' = surface≈t→⊢t ≈t₁ in
    let ⊢s₂ , ⊢s₂' = surface≈t→⊢t ≈t₂ in
    st-if ⊢t ⊢s₁ ⊢s₂ x , st-if ⊢t' ⊢s₁' ⊢s₂' x
surface≈t→⊢t (≈-ref ≈t x)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    st-ref ⊢t x , st-ref ⊢t' x
surface≈t→⊢t (≈-deref ≈t)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    st-deref ⊢t , st-deref ⊢t'
surface≈t→⊢t (≈-assign ≈t ≈t₁ x x₁ x₂)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    let ⊢s , ⊢s' = surface≈t→⊢t ≈t₁ in
    st-assign ⊢t ⊢s x x₁ x₂ , st-assign ⊢t' ⊢s' x x₁ x₂
surface≈t→⊢t (≈-anno ≈t x)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    st-anno ⊢t x , st-anno ⊢t' x
surface≈t→⊢t (≈-let ≈t ≈t₁)
  = let ⊢t , ⊢t' = surface≈t→⊢t ≈t in
    let ⊢s , ⊢s' = surface≈t→⊢t ≈t₁ in
    st-let ⊢t ⊢s , st-let ⊢t' ⊢s'

open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.Surface.Compile
open import GradualReference.Surface.CompilePreservation
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.Noninterference.AddrCtx
open import GradualReference.Noninterference.ObservedEquiv

≈-surface→complie
  : ∀ {ℓₒ Γ gc} {t₁ t₂ : STerm n} {T}
  → Γ ⨾ gc ⊢ t₁ ≈[ ℓₒ ]s≈ t₂ ⦂ T
  --------------------------------
  → ∃[ s₁ ] ∃[ s₂ ]
      Γ ⨾ gc ⊢ t₁ ⦂ T ↝ s₁
    × Γ ⨾ gc ⊢ t₂ ⦂ T ↝ s₂
    × A-∅ ∣ Γ ∣ Σ-∅ ⨾ Σ-∅ ∣ gc ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ T
≈-surface→complie (≈-unit x) = _ , _ , c-unit , c-unit , ≈-val (≈-val-low x ≈-unit ⊢𝓁)
≈-surface→complie (≈-bool x) = _ , _ , c-bool , c-bool , ≈-val (≈-val-low x ≈-bool ⊢𝓁)
≈-surface→complie {ℓₒ = ℓₒ} (≈-lam {ℓ = ℓ} x ≈t) 
  using s , s' , t↝s , t↝s' , ≈s ← ≈-surface→complie ≈t
  = _ , _ , c-lam t↝s , c-lam t↝s' , ≈-val (≈-val-low x (≈-lam ≈s ⊢to-coe-1 ⊢to-coe-g-1 ⊢to-coe-1) ⊢𝓁)
≈-surface→complie (≈-unit-opaque x) = _ , _ , c-unit , c-unit , ≈-val (≈-val-high x x (t-unit ⊢𝓁) (t-unit ⊢𝓁))
≈-surface→complie (≈-bool-opauqe x) = _ , _ , c-bool , c-bool , ≈-val (≈-val-high x x (t-bool ⊢𝓁) (t-bool ⊢𝓁))
≈-surface→complie (≈-lam-opauqe x (st-lam ⊢t) (st-lam ⊢t'))
  using _ , t↝s ← typing→compile ⊢t
  using _ , t↝s' ← typing→compile ⊢t'
  = _ , _ , c-lam t↝s , c-lam t↝s' , ≈-val (≈-val-high x x (compile-preserve-type (c-lam t↝s)) (compile-preserve-type (c-lam t↝s')))
≈-surface→complie (≈-var x) = _ , _ , c-var x , c-var x , ≈-var x
≈-surface→complie (≈-app ≈t ≈s x x₁ x₂)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  using _ , _ , s₁↝ , s₂↝ , ≈cs ← ≈-surface→complie ≈s
  = _ , _ , c-app t₁↝ s₁↝ x x₁ x₂ , c-app t₂↝ s₂↝ x x₁ x₂
  , ≈-app (≈-cast ≈ct (⊢to-coe (≾ᵀ-Type (≾ᴿ-[]→ ≾ᵀ-refl (≾-̃⋎ x₂ x₁) ≾ᵀ-refl) ≾-refl))) (≈-cast ≈cs (⊢to-coe x))
≈-surface→complie (≈-binary ≈t ≈s)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  using _ , _ , s₁↝ , s₂↝ , ≈cs ← ≈-surface→complie ≈s
  = _ , _ , c-binary t₁↝ s₁↝ , c-binary t₂↝ s₂↝ , ≈-binary ≈ct ≈cs
≈-surface→complie (≈-if {S = S} {S₁ = S₁} {S₂ = S₂} ≈t ≈s ≈s' x)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  using _ , _ , s₁↝ , s₂↝ , ≈cs ← ≈-surface→complie ≈s
  using _ , _ , s₁↝' , s₂↝' , ≈cs' ← ≈-surface→complie ≈s'
  = _ , _ , c-if t₁↝ s₁↝ s₁↝' x , c-if t₂↝ s₂↝ s₂↝' x
  , ≈-if ≈ct (≈-cast ≈cs (⊢to-coe (proj₁ (⋎-≾ᵀ {S₁} {S₂} {S} x)))) (≈-cast ≈cs' (⊢to-coe (proj₂ (⋎-≾ᵀ {S₁} {S₂} {S} x))))
≈-surface→complie (≈-ref ≈t x)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  = _ , _ , c-ref t₁↝ x , c-ref t₂↝ x , ≈-ref ≈ct x
≈-surface→complie (≈-deref ≈t)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  = _ , _ , c-deref t₁↝ , c-deref t₂↝ , ≈-deref ≈ct
≈-surface→complie (≈-assign ≈t ≈s x x₁ x₂)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  using _ , _ , s₁↝ , s₂↝ , ≈cs ← ≈-surface→complie ≈s
  = _ , _ , c-assign t₁↝ s₁↝ x x₁ x₂ , c-assign t₂↝ s₂↝ x x₁ x₂
  , ≈-assign ≈ct (≈-cast ≈cs (⊢to-coe x)) x₂ x₁
≈-surface→complie (≈-anno ≈t x)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  = _ , _ , c-anno t₁↝ x , c-anno t₂↝ x , ≈-cast ≈ct (⊢to-coe x)
≈-surface→complie (≈-let ≈t ≈s)
  using _ , _ , t₁↝ , t₂↝ , ≈ct ← ≈-surface→complie ≈t
  using _ , _ , s₁↝ , s₂↝ , ≈cs ← ≈-surface→complie ≈s
  = _ , _ , c-let t₁↝ s₁↝ , c-let t₂↝ s₂↝ , ≈-let ≈ct ≈cs