open import Data.Nat using (ℕ; suc)
open import Data.Maybe
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module Type.Precision {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Label.Precision
open import Type.Type


infix 4 _⊑ᵀ_
infix 4 _⊑ᴿ_

data _⊑ᵀ_ : Type → Type → Set

data _⊑ᴿ_ : RawType → RawType → Set where
  ⊑ᴿ-Bool : Bool ⊑ᴿ Bool
  ⊑ᴿ-Unit : Unit ⊑ᴿ Unit
  ⊑ᴿ-Ref : ∀ {T S} → T ⊑ᵀ S → Ref T ⊑ᴿ Ref S
  ⊑ᴿ-[]→ : ∀ {T S T' S' g g'} → T ⊑ᵀ T' → g ⊑ᵍ g' → S ⊑ᵀ S' → T -[ g ]→ S ⊑ᴿ T' -[ g' ]→ S'

data _⊑ᵀ_ where
  ⊑ᵀ-Type : ∀ {R R' g g'} → R ⊑ᴿ R' → g ⊑ᵍ g' → R ofᵀ g ⊑ᵀ R' ofᵀ g'

joinTG-⊑
  : ∀ {T T' g g'}
  → T ⊑ᵀ T'
  → g ⊑ᵍ g' 
  -------------------------------
  → joinTG T g ⊑ᵀ joinTG T' g'
joinTG-⊑ (⊑ᵀ-Type R⊑R' ⊑ᵍ-⋆) g⊑g' = ⊑ᵀ-Type R⊑R' ⊑ᵍ-⋆
joinTG-⊑ (⊑ᵀ-Type R⊑R' ⊑ᵍ-l) ⊑ᵍ-⋆ = ⊑ᵀ-Type R⊑R' ⊑ᵍ-⋆
joinTG-⊑ (⊑ᵀ-Type R⊑R' ⊑ᵍ-l) ⊑ᵍ-l = ⊑ᵀ-Type R⊑R' ⊑ᵍ-l

⊑ᵀ-refl : ∀ {T} → T ⊑ᵀ T

⊑ᴿ-refl : ∀ {R} → R ⊑ᴿ R
⊑ᴿ-refl {Bool} = ⊑ᴿ-Bool
⊑ᴿ-refl {Unit} = ⊑ᴿ-Unit
⊑ᴿ-refl {Ref T} = ⊑ᴿ-Ref ⊑ᵀ-refl
⊑ᴿ-refl {x -[ x₁ ]→ x₂} = ⊑ᴿ-[]→ ⊑ᵀ-refl ⊑ᵍ-refl ⊑ᵀ-refl

⊑ᵀ-refl {R ofᵀ g} = ⊑ᵀ-Type ⊑ᴿ-refl ⊑ᵍ-refl

⊑ᵀ-≾
  : ∀ {T T' S S'}
  → T ≾ᵀ S
  → T ⊑ᵀ T'
  → S ⊑ᵀ S'
  -------------
  → T' ≾ᵀ S'

⊑ᴿ-≾
  : ∀ {R₁ R₁' R₂ R₂'}
  → R₁ ≾ᴿ R₂
  → R₁ ⊑ᴿ R₁'
  → R₂ ⊑ᴿ R₂'
  --------------
  → R₁' ≾ᴿ R₂'
⊑ᴿ-≾ ≾ᴿ-Bool ⊑ᴿ-Bool ⊑ᴿ-Bool = ≾ᴿ-Bool
⊑ᴿ-≾ ≾ᴿ-Unit ⊑ᴿ-Unit ⊑ᴿ-Unit = ≾ᴿ-Unit
⊑ᴿ-≾ (≾ᴿ-Ref T₂≾T₁ T₁≾T₂) (⊑ᴿ-Ref T₁⊑T₁') (⊑ᴿ-Ref T₂⊑T₂')
  = ≾ᴿ-Ref (⊑ᵀ-≾ T₂≾T₁ T₂⊑T₂' T₁⊑T₁') (⊑ᵀ-≾ T₁≾T₂ T₁⊑T₁' T₂⊑T₂')
⊑ᴿ-≾ (≾ᴿ-[]→ T₂≾T₁ g₂≾g₁ S₁≾S₂) (⊑ᴿ-[]→ T₁⊑T₁' g₁⊑g₁' S₁⊑S₁') (⊑ᴿ-[]→ T₂⊑T₂' g₂⊑g₂' S₂⊑S₂')
  = ≾ᴿ-[]→ (⊑ᵀ-≾ T₂≾T₁ T₂⊑T₂' T₁⊑T₁') (⊑ᵍ-≾ g₂≾g₁ g₂⊑g₂' g₁⊑g₁') (⊑ᵀ-≾ S₁≾S₂ S₁⊑S₁' S₂⊑S₂')

⊑ᵀ-≾ (≾ᵀ-Type R₁≾R₂ g₁≾g₂) (⊑ᵀ-Type R₁⊑R₁' g₁⊑g₁') (⊑ᵀ-Type R₂⊑R₂' g₂⊑g₂')
  = ≾ᵀ-Type (⊑ᴿ-≾ R₁≾R₂ R₁⊑R₁' R₂⊑R₂') (⊑ᵍ-≾ g₁≾g₂ g₁⊑g₁' g₂⊑g₂')

⊑-∧ᵀ
  : ∀ {S₁ S₂ S S₁' S₂'}
  → S₁ ∧ᵀ S₂ ≡ just S
  → S₁ ⊑ᵀ S₁'
  → S₂ ⊑ᵀ S₂'
  -------------------------------------------
  → ∃[ S' ] S₁' ∧ᵀ S₂' ≡ just S' × S ⊑ᵀ S'

⊑-∧ᴿ
  : ∀ {R₁ R₂ R R₁' R₂'}
  → R₁ ∧ᴿ R₂ ≡ just R
  → R₁ ⊑ᴿ R₁'
  → R₂ ⊑ᴿ R₂'
  -------------------------------------------
  → ∃[ R' ] R₁' ∧ᴿ R₂' ≡ just R' × R ⊑ᴿ R'

⊑-⋎ᴿ
  : ∀ {R₁ R₂ R R₁' R₂'}
  → R₁ ⋎ᴿ R₂ ≡ just R
  → R₁ ⊑ᴿ R₁'
  → R₂ ⊑ᴿ R₂'
  -------------------------------------------
  → ∃[ R' ] R₁' ⋎ᴿ R₂' ≡ just R' × R ⊑ᴿ R'

⊑-⋎ᵀ
  : ∀ {S₁ S₂ S S₁' S₂'}
  → S₁ ⋎ᵀ S₂ ≡ just S
  → S₁ ⊑ᵀ S₁'
  → S₂ ⊑ᵀ S₂'
  -------------------------------------------
  → ∃[ S' ] S₁' ⋎ᵀ S₂' ≡ just S' × S ⊑ᵀ S'

⊑-⋏ᴿ
  : ∀ {R₁ R₂ R R₁' R₂'}
  → R₁ ⋏ᴿ R₂ ≡ just R
  → R₁ ⊑ᴿ R₁'
  → R₂ ⊑ᴿ R₂'
  -------------------------------------------
  → ∃[ R' ] R₁' ⋏ᴿ R₂' ≡ just R' × R ⊑ᴿ R'

⊑-⋏ᵀ
  : ∀ {S₁ S₂ S S₁' S₂'}
  → S₁ ⋏ᵀ S₂ ≡ just S
  → S₁ ⊑ᵀ S₁'
  → S₂ ⊑ᵀ S₂'
  -------------------------------------------
  → ∃[ S' ] S₁' ⋏ᵀ S₂' ≡ just S' × S ⊑ᵀ S'

⊑-∧ᴿ refl ⊑ᴿ-Bool ⊑ᴿ-Bool = Bool , refl , ⊑ᴿ-Bool
⊑-∧ᴿ refl ⊑ᴿ-Unit ⊑ᴿ-Unit = Unit , refl , ⊑ᴿ-Unit
⊑-∧ᴿ eq (⊑ᴿ-Ref {T = T₁} T₁⊑T₁') (⊑ᴿ-Ref {T = T₂} T₂⊑T₂')
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with eq
... | refl
  with ⊑-∧ᵀ T₁∧T₂≡T T₁⊑T₁' T₂⊑T₂'
... | T' , eq' , T⊑T'
  rewrite eq' 
    = Ref T' , refl , ⊑ᴿ-Ref T⊑T'
⊑-∧ᴿ eq (⊑ᴿ-[]→ {T = T₁} {S = S₁} {g = g₁} {g' = g₁'} T₁⊑T₁' g₁⊑g₁' S₁⊑S₁') (⊑ᴿ-[]→ {T = T₂} {S = S₂} {g = g₂} {g' = g₂'} T₂⊑T₂' g₂⊑g₂' S₂⊑S₂')
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with g₁ ∧ᵍ g₂ in g₁∧g₂≡g
... | just g
  with S₁ ∧ᵀ S₂ in S₁∧S₂≡S
... | just S
  with eq
... | refl
  with ⊑-∧ᵀ T₁∧T₂≡T T₁⊑T₁' T₂⊑T₂'
... | T' , eqT , T⊑T'
  with ⊑ᵍ-∧ g₁∧g₂≡g g₁⊑g₁' g₂⊑g₂'
... | g' , eqG , g⊑g'
  with ⊑-∧ᵀ S₁∧S₂≡S S₁⊑S₁' S₂⊑S₂'
... | S' , eqS , S⊑S'
  rewrite eqT | eqG | eqS
  = T' -[ g' ]→ S' , refl , ⊑ᴿ-[]→ T⊑T' g⊑g' S⊑S'

⊑-∧ᵀ eq (⊑ᵀ-Type {R = R₁} {g = g₁} {g' = g₁'} R₁⊑R₁' g₁⊑g₁') (⊑ᵀ-Type {R = R₂} {g = g₂} {g' = g₂'} R₂⊑R₂' g₂⊑g₂')
  with R₁ ∧ᴿ R₂ in R₁∧R₂≡R
... | just R
  with g₁ ∧ᵍ g₂ in g₁∧g₂≡g
... | just g
  with eq
... | refl
  with ⊑-∧ᴿ R₁∧R₂≡R R₁⊑R₁' R₂⊑R₂'
... | R' , eqR , R⊑R'
  with ⊑ᵍ-∧ g₁∧g₂≡g g₁⊑g₁' g₂⊑g₂'
... | g' , eqG , g⊑g'
  rewrite eqR | eqG
  = R' ofᵀ g' , refl , ⊑ᵀ-Type R⊑R' g⊑g'

⊑-⋏ᵀ eq (⊑ᵀ-Type {R = R₁} {g = g₁} {g' = g₁'} R₁⊑R₁' g₁⊑g₁') (⊑ᵀ-Type {R = R₂} {g = g₂} {g' = g₂'} R₂⊑R₂' g₂⊑g₂')
  with R₁ ⋏ᴿ R₂ in R₁⋏R₂≡R
... | just R
  with eq
... | refl
  with ⊑-⋏ᴿ R₁⋏R₂≡R R₁⊑R₁' R₂⊑R₂'
... | R' , eqR' , R⊑R'
  rewrite eqR'
  = R' ofᵀ (g₁' ̃⋏ g₂') , refl , ⊑ᵀ-Type R⊑R' (⊑ᵍ-̃⋏ g₁⊑g₁' g₂⊑g₂')

⊑-⋏ᴿ refl ⊑ᴿ-Bool ⊑ᴿ-Bool = Bool , refl , ⊑ᴿ-Bool
⊑-⋏ᴿ refl ⊑ᴿ-Unit ⊑ᴿ-Unit = Unit , refl , ⊑ᴿ-Unit
⊑-⋏ᴿ eq (⊑ᴿ-Ref {T = T₁} T₁⊑T₁') (⊑ᴿ-Ref {T = T₂} T₂⊑T₂')
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with eq
... | refl
  with ⊑-∧ᵀ T₁∧T₂≡T T₁⊑T₁' T₂⊑T₂'
... | T' , eq' , T⊑T'
  rewrite eq' 
    = Ref T' , refl , ⊑ᴿ-Ref T⊑T'
⊑-⋏ᴿ eq (⊑ᴿ-[]→ {T = T₁} {S = S₁} {g = g₁} {g' = g₁'} T₁⊑T₁' g₁⊑g₁' S₁⊑S₁') (⊑ᴿ-[]→ {T = T₂} {S = S₂} {g = g₂} {g' = g₂'} T₂⊑T₂' g₂⊑g₂' S₂⊑S₂')
  with T₁ ⋎ᵀ T₂ in T₁⋎T₂≡T
... | just T
  with S₁ ⋏ᵀ S₂ in S₁⋏S₂≡S
... | just S
  with eq
... | refl
  with ⊑-⋎ᵀ T₁⋎T₂≡T T₁⊑T₁' T₂⊑T₂' | ⊑-⋏ᵀ S₁⋏S₂≡S S₁⊑S₁' S₂⊑S₂'
... | T' , eqT , T⊑T' | S' , eqS , S⊑S'
  rewrite eqT | eqS
  = T' -[ g₁' ̃⋎ g₂' ]→ S' , refl , ⊑ᴿ-[]→ T⊑T' (⊑ᵍ-̃⋎ g₁⊑g₁' g₂⊑g₂') S⊑S'



⊑-⋎ᵀ eq (⊑ᵀ-Type {R = R₁} {g = g₁} {g' = g₁'} R₁⊑R₁' g₁⊑g₁') (⊑ᵀ-Type {R = R₂} {g = g₂} {g' = g₂'} R₂⊑R₂' g₂⊑g₂')
  with R₁ ⋎ᴿ R₂ in R₁⋎R₂≡R
... | just R
  with eq
... | refl
  with ⊑-⋎ᴿ R₁⋎R₂≡R R₁⊑R₁' R₂⊑R₂'
... | R' , eqR' , R⊑R'
  rewrite eqR'
  = R' ofᵀ (g₁' ̃⋎ g₂') , refl , ⊑ᵀ-Type R⊑R' (⊑ᵍ-̃⋎ g₁⊑g₁' g₂⊑g₂')

⊑-⋎ᴿ refl ⊑ᴿ-Bool ⊑ᴿ-Bool = Bool , refl , ⊑ᴿ-Bool
⊑-⋎ᴿ refl ⊑ᴿ-Unit ⊑ᴿ-Unit = Unit , refl , ⊑ᴿ-Unit
⊑-⋎ᴿ eq (⊑ᴿ-Ref {T = T₁} T₁⊑T₁') (⊑ᴿ-Ref {T = T₂} T₂⊑T₂')
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with eq
... | refl
  with ⊑-∧ᵀ T₁∧T₂≡T T₁⊑T₁' T₂⊑T₂'
... | T' , eq' , T⊑T'
  rewrite eq' 
    = Ref T' , refl , ⊑ᴿ-Ref T⊑T'
⊑-⋎ᴿ eq (⊑ᴿ-[]→ {T = T₁} {S = S₁} {g = g₁} {g' = g₁'} T₁⊑T₁' g₁⊑g₁' S₁⊑S₁') (⊑ᴿ-[]→ {T = T₂} {S = S₂} {g = g₂} {g' = g₂'} T₂⊑T₂' g₂⊑g₂' S₂⊑S₂')
  with T₁ ⋏ᵀ T₂ in T₁⋏T₂≡T
... | just T
  with S₁ ⋎ᵀ S₂ in S₁⋎S₂≡S
... | just S
  with eq
... | refl
  with ⊑-⋏ᵀ T₁⋏T₂≡T T₁⊑T₁' T₂⊑T₂' | ⊑-⋎ᵀ S₁⋎S₂≡S S₁⊑S₁' S₂⊑S₂'
... | T' , eqT , T⊑T' | S' , eqS , S⊑S'
  rewrite eqT | eqS
  = T' -[ g₁' ̃⋏ g₂' ]→ S' , refl , ⊑ᴿ-[]→ T⊑T' (⊑ᵍ-̃⋏ g₁⊑g₁' g₂⊑g₂') S⊑S'

⋎ᵀ⊑ᵀ→⊑ᵀ
  : ∀ {T T' S S' TS TS'}
  → T ⊑ᵀ T'
  → S ⊑ᵀ S'
  → T ⋎ᵀ S ≡ just TS
  → T' ⋎ᵀ S' ≡ just TS'
  -------------------------
  → TS ⊑ᵀ TS'
⋎ᵀ⊑ᵀ→⊑ᵀ T⊑T' S⊑S' eq1 eq2
  with ⊑-⋎ᵀ eq1 T⊑T' S⊑S'
... | _ , eq3 , TS⊑TS'
  with trans (sym eq2) eq3
... | refl = TS⊑TS'