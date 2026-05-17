open import Data.Product using (∃-syntax; _×_; _,_)
open import Data.Nat
open import Data.Vec using (here; there; _∷_)
open import Data.Fin using (Fin; punchOut) renaming (zero to fzero; suc to fsuc; _≟_ to _≟ᶠ_)

open import Label.SecurityLattice
open import Common


module Type.ContextPrecision
  {{ 𝓛 : Lattice }}
  where

open import Label.GLabel
open import Type.Type
open import Type.Context
open import Label.Precision
open import Type.Precision

private
    variable n : ℕ

infix 4 _⊑ᴳ_

data _⊑ᴳ_ : ∀ {n} → Context n → Context n → Set where
  ⊑ᴳ-∅ : ∅ ⊑ᴳ ∅
  ⊑ᴳ-extend
    : ∀ {Γ Γ' : Context n} {T T'}
    → Γ ⊑ᴳ Γ'
    → T ⊑ᵀ T'
    ---------------------
    → Γ ⸴ T ⊑ᴳ Γ' ⸴ T'

∅⊑∅ : ∅ ⊑ᴳ ∅
∅⊑∅ = ⊑ᴳ-∅

⊑ᴳ-apply
  : ∀ {Γ Γ' : Context n}
  → Γ ⊑ᴳ Γ'
  → ∀ {x T}
  → Γ ∋ x ⦂ T
  → ∃[ T' ] Γ' ∋ x ⦂ T' × T  ⊑ᵀ T'
⊑ᴳ-apply (⊑ᴳ-extend Γ⊑Γ' T⊑T') {.fzero} {T} here = _ , here , T⊑T'
⊑ᴳ-apply (⊑ᴳ-extend Γ⊑Γ' T⊑T') {.(fsuc _)} {T} (there x∈Γ)
  with ⊑ᴳ-apply Γ⊑Γ' x∈Γ
... | _ , x∈Γ' , S⊑S' = _ , there x∈Γ' , S⊑S'

⊑ᴳ-lift
  : ∀ {Γ Γ' : Context n} {T T'} {x}
  → Γ ⊑ᴳ Γ'
  → T ⊑ᵀ T'
  ---------------------------------
  → liftΓ Γ x T ⊑ᴳ liftΓ Γ' x T'
⊑ᴳ-lift {x = fzero} ⊑ᴳ-∅ T⊑T' = ⊑ᴳ-extend ∅⊑∅ T⊑T'
⊑ᴳ-lift {x = fzero} (⊑ᴳ-extend Γ⊑Γ' S⊑S') T⊑T' = ⊑ᴳ-extend (⊑ᴳ-extend Γ⊑Γ' S⊑S') T⊑T'
⊑ᴳ-lift {x = fsuc x} (⊑ᴳ-extend Γ⊑Γ' S⊑S') T⊑T' = ⊑ᴳ-extend (⊑ᴳ-lift Γ⊑Γ' T⊑T') S⊑S'
