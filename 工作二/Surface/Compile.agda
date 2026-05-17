open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Maybe
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_; ∃-syntax; _,_; proj₁; proj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Common
open import Label.SecurityLattice

module Surface.Compile {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Surface.Syntax
open import CastCalculus.Syntax
open import Surface.Typing
open import Coercion.CLabel
open import Coercion.Coercion

private
  variable n : ℕ

infix 4 _⨾_⊢_⦂_↝_

data _⨾_⊢_⦂_↝_ : Context n → GLabel → STerm n → Type → Term n → Set where
  c-var
    : ∀ {Γ : Context n} {gc x T}
    → Γ ∋ x ⦂ T
    --------------------------------------
    → Γ ⨾ gc ⊢ stm-var x ⦂ T ↝ tm-var x
  
  c-bool
    : ∀ {Γ : Context n} {gc b ℓ}
    --------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-bool b ℓ ⦂ Bool ofᵀ l ℓ ↝ tm-val (r-bool b of 𝓁 ℓ)
  
  c-unit
    : ∀ {Γ : Context n} {gc ℓ}
    ----------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-unit ℓ ⦂ Unit ofᵀ l ℓ ↝ tm-val (r-unit of 𝓁 ℓ)
  
  c-lam
    : ∀ {Γ : Context n} {gc gc' S T t t' ℓ P}
    → Γ ⸴ S ⨾ gc' ⊢ t ⦂ T ↝ t'
    ----------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-lam gc' S t ℓ P ⦂ S -[ gc' ]→ T ofᵀ l ℓ
      ↝ tm-val (r-lam (to-coe-g-1 gc' P) S t' (to-coe-1 S P) (to-coe-1 T P) of 𝓁 ℓ)

  c-binary
    : ∀ {Γ : Context n} {gc t s t' s' op g g'}
    → Γ ⨾ gc ⊢ t ⦂ Bool ofᵀ g ↝ t'
    → Γ ⨾ gc ⊢ s ⦂ Bool ofᵀ g' ↝ s'
    ---------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-binary t op s ⦂ Bool ofᵀ g ̃⋎ g' ↝ tm-binary t' op s'

  c-app
    : ∀ {Γ : Context n} {gc gc' t s T S S' g t' s'} {P}
    → Γ ⨾ gc ⊢ t ⦂ S' -[ gc' ]→ T ofᵀ g ↝ t'
    → Γ ⨾ gc ⊢ s ⦂ S ↝ s'
    → (≾S : S ≾ᵀ S')
    → (g≾gc' : g ≾ gc')
    → (gc≾gc' : gc ≾ gc')
    ---------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-app t s P ⦂ joinTG T g
      ↝ tm-app (tm-cast t' (to-coe (≾ᵀ-Type (≾ᴿ-[]→ (≾ᵀ-refl {S'}) (≾-̃⋎ gc≾gc' g≾gc') (≾ᵀ-refl {T})) (≾-refl {g})) P)) (tm-cast s' (to-coe ≾S P))

  c-if
    : ∀ {Γ : Context n} {gc t t' s₁ s₁' s₂ s₂' g S S₁ S₂ P}
    → Γ ⨾ gc ⊢ t ⦂ Bool ofᵀ g ↝ t'
    → Γ ⨾ gc ̃⋎ g ⊢ s₁ ⦂ S₁ ↝ s₁'
    → Γ ⨾ gc ̃⋎ g ⊢ s₂ ⦂ S₂ ↝ s₂'
    → (eq : S₁ ⋎ᵀ S₂ ≡ just S)
    ----------------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-if t s₁ s₂ P ⦂ joinTG S g
      ↝ tm-if t' (tm-cast s₁' (to-coe {S₁} {S} (proj₁ (⋎-≾ᵀ eq)) P)) (tm-cast s₂' (to-coe {S₂} {S} (proj₂ (⋎-≾ᵀ {S₁} {S₂} {S} eq)) P))
  
  c-assign
    : ∀ {Γ : Context n} {gc t t' s s' g g' R S P}
    → Γ ⨾ gc ⊢ t ⦂ Ref (R ofᵀ g) ofᵀ g' ↝ t'
    → Γ ⨾ gc ⊢ s ⦂ S ↝ s'
    → (S≾Rg : S ≾ᵀ R ofᵀ g)
    → g' ≾ g
    → gc ≾ g
    --------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-assign t s P ⦂ Unit ofᵀ l ⊥
      ↝ tm-assign t' (tm-cast s' (to-coe S≾Rg P)) P
 
  c-ref
    : ∀ {Γ : Context n} {gc g R ℓ t t' P}
    → Γ ⨾ gc ⊢ t ⦂ R ofᵀ g ↝ t'
    → (g≾ℓ : g ≾ l ℓ)
    → gc ≾ l ℓ
    -------------------------------------------------------------------------------------------------------
    → Γ ⨾ gc ⊢ stm-ref ℓ t P ⦂ Ref (R ofᵀ l ℓ) ofᵀ l ⊥
      ↝ tm-ref (R ofᵀ l ℓ) (tm-cast t' (to-coe (≾ᵀ-Type (≾ᴿ-refl {R}) g≾ℓ) P)) P

  c-deref
    : ∀ {Γ : Context n} {gc t t' T g}
    → Γ ⨾ gc ⊢ t ⦂ Ref T ofᵀ g ↝ t'
    ---------------------------------------------------
    → Γ ⨾ gc ⊢ stm-deref t ⦂ joinTG T g ↝ tm-deref t'

  c-anno
    : ∀ {Γ : Context n} {gc s s' S T P}
    → Γ ⨾ gc ⊢ s ⦂ S ↝ s'
    → (S≾T : S ≾ᵀ T)
    --------------------------------------------------
    → Γ ⨾ gc ⊢ stm-anno s T P ⦂ T
      ↝ tm-cast s' (to-coe S≾T P)

  c-let
    : ∀ {Γ : Context n} {gc t t' s s' T S}
    → Γ ⨾ gc ⊢ t ⦂ T ↝ t'
    → Γ ⸴ T ⨾ gc ⊢ s ⦂ S ↝ s'
    --------------------------------------------
    → Γ ⨾ gc ⊢ stm-let t s ⦂ S ↝ tm-let t' s'

typing→compile
  : ∀ {Γ : Context n} {gc t T}
  → Γ ⨾ gc ⊢ t ⦂ T
  --------------------------------
  → ∃[ t' ] Γ ⨾ gc ⊢ t ⦂ T ↝ t'
typing→compile (st-var Γ∋x) = _ , c-var Γ∋x
typing→compile (st-bool) = _ , c-bool
typing→compile (st-unit) = _ , c-unit
typing→compile (st-lam ⊢t)
  = let t' , t↝t' = typing→compile ⊢t
    in _ , c-lam t↝t'
typing→compile (st-binary ⊢t ⊢s)
  = let t' , t↝t' = typing→compile ⊢t in
    let s' , s↝s' = typing→compile ⊢s
    in _ , c-binary t↝t' s↝s'
typing→compile (st-app ⊢t ⊢s S≾S' g≾gc' gc≾gc')
  = let t' , t↝t' = typing→compile ⊢t in
    let s' , s↝s' = typing→compile ⊢s
    in _ , c-app t↝t' s↝s' S≾S' g≾gc' gc≾gc'
typing→compile (st-if ⊢t ⊢s₁ ⊢s₂ SS)
  = let t' , t↝t' = typing→compile ⊢t in
    let s₁' , s₁↝s₁' = typing→compile ⊢s₁ in
    let s₂' , s₂↝s₂' = typing→compile ⊢s₂
    in _ , c-if t↝t' s₁↝s₁' s₂↝s₂' SS
typing→compile (st-assign ⊢t ⊢s S≾ g'≾g gc≾g)
  = let t' , t↝t' = typing→compile ⊢t in
    let s' , s↝s' = typing→compile ⊢s
    in _ , c-assign t↝t' s↝s' S≾ g'≾g gc≾g
typing→compile (st-ref ⊢t gc≾ℓ g≾ℓ)
  = let t' , t↝t' = typing→compile ⊢t
    in _ , c-ref t↝t' gc≾ℓ g≾ℓ
typing→compile (st-deref ⊢t)
  = let _ , t↝t' = typing→compile ⊢t
    in _ , c-deref t↝t'
typing→compile (st-anno ⊢s S≾T)
  = let _ , s↝s' = typing→compile ⊢s
    in _ , c-anno s↝s' S≾T
typing→compile (st-let ⊢t ⊢s)
  = let _ , t↝t' = typing→compile ⊢t in
    let _ , s↝s' = typing→compile ⊢s
    in _ , c-let t↝t' s↝s'

compile→typing
  : ∀ {Γ : Context n} {gc t t' T}
  → Γ ⨾ gc ⊢ t ⦂ T ↝ t'
  --------------------------------
  → Γ ⨾ gc ⊢ t ⦂ T
compile→typing (c-var x) = st-var x 
compile→typing c-bool = st-bool
compile→typing c-unit = st-unit
compile→typing (c-lam t↝t') = st-lam (compile→typing t↝t')
compile→typing (c-binary t↝t' s↝s') = st-binary (compile→typing t↝t') (compile→typing s↝s')
compile→typing (c-app t↝t' s↝s' x x₁ x₂) = st-app (compile→typing t↝t') (compile→typing s↝s') x x₁ x₂
compile→typing (c-if t↝t' s₁↝s₁' s₂↝s₂' x) = st-if (compile→typing t↝t') (compile→typing s₁↝s₁') (compile→typing s₂↝s₂') x
compile→typing (c-assign t↝t' s↝s' x x₁ x₂) = st-assign (compile→typing t↝t') (compile→typing s↝s') x x₁ x₂
compile→typing (c-ref t↝t' x x₁) = st-ref (compile→typing t↝t') x x₁
compile→typing (c-deref t↝t') = st-deref (compile→typing t↝t')
compile→typing (c-anno t↝t' x) = st-anno (compile→typing t↝t') x
compile→typing (c-let t↝t' s↝s') = st-let (compile→typing t↝t') (compile→typing s↝s')
