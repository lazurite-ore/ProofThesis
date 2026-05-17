open import Data.Nat using (ℕ; suc)
open import Data.Maybe
open import Data.Product using (_×_; _,_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Function using (case_of_)


open import Label.SecurityLattice

module Type.Type {{ 𝓛 : Lattice }} where

open import Label.GLabel {{𝓛}}

infix 8 _-[_]→_
infix 7 _ofᵀ_

data Type : Set

data RawType : Set where
  Bool : RawType
  Unit : RawType
  Ref_ : Type → RawType
  _-[_]→_ : Type → GLabel → Type → RawType

data Type where
  _ofᵀ_ : RawType → GLabel → Type
  -- ○ : Type

≡-type-dec : ∀ (T S : Type) → Dec (T ≡ S)

≡-raw-type-dec : ∀ (R R' : RawType) → Dec (R ≡ R')
≡-raw-type-dec Bool Bool = yes refl
≡-raw-type-dec Bool Unit = no λ ()
≡-raw-type-dec Bool (Ref x) = no λ ()
≡-raw-type-dec Bool (x -[ x₁ ]→ x₂) = no λ ()
≡-raw-type-dec Unit Bool = no λ ()
≡-raw-type-dec Unit Unit = yes refl
≡-raw-type-dec Unit (Ref x) = no λ ()
≡-raw-type-dec Unit (x -[ x₁ ]→ x₂) = no λ ()
≡-raw-type-dec (Ref x) Bool = no λ ()
≡-raw-type-dec (Ref x) Unit = no λ ()
≡-raw-type-dec (Ref T) (Ref S) with ≡-type-dec T S
... | yes refl = yes refl
... | no neq = no λ { refl → neq refl }
≡-raw-type-dec (Ref x) (x₁ -[ x₂ ]→ x₃) = no λ ()
≡-raw-type-dec (x -[ x₁ ]→ x₂) Bool = no λ ()
≡-raw-type-dec (x -[ x₁ ]→ x₂) Unit = no λ ()
≡-raw-type-dec (x -[ x₁ ]→ x₂) (Ref x₃) = no λ ()
≡-raw-type-dec (T -[ g ]→ S) (T' -[ g' ]→ S')
  with ≡-type-dec T T' | ≡-type-dec S S' | ≡-dec-glabel g g'
... | yes refl | yes refl | yes refl = yes refl
... | yes refl | no neq | _ = no λ { refl → neq refl }
... | yes refl | yes refl | no neq = no λ { refl → neq refl }
... | no neq | _ | _ = no λ { refl → neq refl }

≡-type-dec (R ofᵀ g) (R' ofᵀ g')
  with ≡-raw-type-dec R R' | ≡-dec-glabel g g'
... | yes refl | yes refl = yes refl
... | yes refl | no neq = no λ { refl → neq refl }
... | no neq | _ = no λ { refl → neq refl }
-- ≡-type-dec (_ ofᵀ _) ○ = no λ ()
-- ≡-type-dec ○ (_ ofᵀ _) = no λ ()
-- ≡-type-dec ○ ○ = yes refl

infix 4 _≾ᵀ_
infix 4 _≾ᴿ_

data _≾ᵀ_ : Type → Type → Set

data _≾ᴿ_ : RawType → RawType → Set where
  ≾ᴿ-Bool : Bool ≾ᴿ Bool
  ≾ᴿ-Unit : Unit ≾ᴿ Unit
  ≾ᴿ-Ref : ∀ {T T'} → T' ≾ᵀ T → T ≾ᵀ T' → Ref T ≾ᴿ Ref T'
  ≾ᴿ-[]→ : ∀ {T S T' S' g g'} → T' ≾ᵀ T → g' ≾ g → S ≾ᵀ S' → T -[ g ]→ S ≾ᴿ T' -[ g' ]→ S'

data _≾ᵀ_ where
  ≾ᵀ-Type : ∀ {R R' g g'} → R ≾ᴿ R' → g ≾ g' → R ofᵀ g ≾ᵀ R' ofᵀ g'
  -- ≾ᵀ-Opaque : ○ ≾ᵀ ○

≾ᵀ-refl : ∀ {T} → T ≾ᵀ T

≾ᴿ-refl : ∀ {R} → R ≾ᴿ R
≾ᴿ-refl {Bool} = ≾ᴿ-Bool
≾ᴿ-refl {Unit} = ≾ᴿ-Unit
≾ᴿ-refl {Ref T} = ≾ᴿ-Ref ≾ᵀ-refl ≾ᵀ-refl
≾ᴿ-refl {T -[ g ]→ S} = ≾ᴿ-[]→ ≾ᵀ-refl ≾-refl ≾ᵀ-refl

≾ᵀ-refl {R ofᵀ g} = ≾ᵀ-Type ≾ᴿ-refl ≾-refl
-- ≾ᵀ-refl {○} = ≾ᵀ-Opaque

infix 5 _∼ᴿ_
infix 5 _∼ᵀ_

data _∼ᴿ_ : RawType → RawType → Set
data _∼ᵀ_ : Type → Type → Set

data _∼ᴿ_ where
  ∼ᴿ-Bool : Bool ∼ᴿ Bool
  ∼ᴿ-Unit : Unit ∼ᴿ Unit
  ∼ᴿ-Ref : ∀ {T₁ T₂} → T₁ ∼ᵀ T₂ → Ref T₁ ∼ᴿ Ref T₂
  ∼ᴿ-[]→
    : ∀ {T₁ T₂ g₁ g₂ S₁ S₂}
    → T₁ ∼ᵀ T₂
    → g₁ ∼ g₂
    → S₁ ∼ᵀ S₂
    -------------------------------------
    → T₁ -[ g₁ ]→ S₁ ∼ᴿ T₂ -[ g₂ ]→ S₂

data _∼ᵀ_ where
  ∼ᵀ-Type
    : ∀ {R₁ R₂ g₁ g₂}
    → R₁ ∼ᴿ R₂
    → g₁ ∼ g₂
    ---------------------------
    → R₁ ofᵀ g₁ ∼ᵀ R₂ ofᵀ g₂

infixl 6 _∧ᴿ_
infixl 6 _∧ᵀ_

_∧ᴿ_ : RawType → RawType → Maybe RawType
_∧ᵀ_ : Type → Type → Maybe Type

Bool ∧ᴿ Bool = just Bool
Unit ∧ᴿ Unit = just Unit
(Ref T₁) ∧ᴿ (Ref T₂) with T₁ ∧ᵀ T₂
... | just T₁∧T₂ = just (Ref T₁∧T₂)
... | nothing = nothing
T₁ -[ g₁ ]→ S₁ ∧ᴿ T₂ -[ g₂ ]→ S₂
  with T₁ ∧ᵀ T₂ | g₁ ∧ᵍ g₂ | S₁ ∧ᵀ S₂
... | just T₁∧T₂ | just g₁∧g₂ | just S₁∧S₂ = just (T₁∧T₂ -[ g₁∧g₂ ]→ S₁∧S₂)
... | nothing | _ | _ = nothing
... | just _ | nothing | _ = nothing
... | just _ | just _ | nothing = nothing
_ ∧ᴿ _ = nothing

R₁ ofᵀ g₁ ∧ᵀ R₂ ofᵀ g₂
  with R₁ ∧ᴿ R₂ | g₁ ∧ᵍ g₂
... | just R₁∧R₂ | just g₁∧g₂ = just (R₁∧R₂ ofᵀ g₁∧g₂)
... | _ | _ = nothing

∧ᵀ-∼
  : ∀ {T₁ T₂ T}
  → T₁ ∧ᵀ T₂ ≡ just T
  → T₁ ∼ᵀ T × T₂ ∼ᵀ T

∧ᴿ-∼
  : ∀ {R₁ R₂ R}
  → R₁ ∧ᴿ R₂ ≡ just R
  → R₁ ∼ᴿ R × R₂ ∼ᴿ R

∧ᴿ-∼ {Bool} {Bool} refl = ∼ᴿ-Bool , ∼ᴿ-Bool
∧ᴿ-∼ {Unit} {Unit} refl = ∼ᴿ-Unit , ∼ᴿ-Unit
∧ᴿ-∼ {Ref T₁} {Ref T₂}
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | nothing = λ ()
... | just T = λ { refl → let T₁∼T , T₂∼T = ∧ᵀ-∼ {T₁} {T₂} T₁∧T₂≡T in ∼ᴿ-Ref T₁∼T , ∼ᴿ-Ref T₂∼T }
∧ᴿ-∼ {T₁ -[ g₁ ]→ S₁} {T₂ -[ g₂ ]→ S₂}
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T | g₁ ∧ᵍ g₂ in g₁∧g₂≡g | S₁ ∧ᵀ S₂ in S₁∧S₂≡S
... | just T | just g | just S
  = λ { refl →
    let T₁∼T , T₂∼T = ∧ᵀ-∼ {T₁} {T₂} T₁∧T₂≡T in
    let g₁∼g , g₂∼g = ∧ᵍ-∼ {g₁} {g₂} g₁∧g₂≡g in
    let S₁∼S , S₂∼S = ∧ᵀ-∼ {S₁} {S₂} S₁∧S₂≡S
    in ∼ᴿ-[]→ T₁∼T g₁∼g S₁∼S , ∼ᴿ-[]→ T₂∼T g₂∼g S₂∼S
  }
... | just _ | just _ | nothing = λ ()
... | just _ | nothing | _ = λ ()
... | nothing | _ | _ = λ ()

∧ᵀ-∼ {R₁ ofᵀ g₁} {R₂ ofᵀ g₂}
  with R₁ ∧ᴿ R₂ in R₁∧R₂≡R | g₁ ∧ᵍ g₂ in g₁∧g₂≡g
... | just R | just g = λ { refl →
    let R₁∼R , R₂∼R = ∧ᴿ-∼ {R₁} {R₂} R₁∧R₂≡R in
    let g₁∼g , g₂∼g = ∧ᵍ-∼ {g₁} {g₂} g₁∧g₂≡g
    in ∼ᵀ-Type R₁∼R g₁∼g , ∼ᵀ-Type R₂∼R g₂∼g
  }
... | just _ | nothing = λ ()
... | nothing | _ = λ ()

∼ᴿ-≾
  : ∀ {R₁ R₂}
  → R₁ ∼ᴿ R₂
  → R₁ ≾ᴿ R₂ × R₂ ≾ᴿ R₁

∼ᵀ-≾
  : ∀ {T₁ T₂}
  → T₁ ∼ᵀ T₂
  → T₁ ≾ᵀ T₂ × T₂ ≾ᵀ T₁

∼ᴿ-≾ ∼ᴿ-Bool = ≾ᴿ-Bool , ≾ᴿ-Bool
∼ᴿ-≾ ∼ᴿ-Unit = ≾ᴿ-Unit , ≾ᴿ-Unit
∼ᴿ-≾ (∼ᴿ-Ref T₁∼T₂)
  = let T₁≾T₂ , T₂≾T₁ = ∼ᵀ-≾ T₁∼T₂
    in ≾ᴿ-Ref T₂≾T₁ T₁≾T₂ , ≾ᴿ-Ref T₁≾T₂ T₂≾T₁
∼ᴿ-≾ (∼ᴿ-[]→ T₁∼T₂ g₁∼g₂ S₁∼S₂)
  = let T₁≾T₂ , T₂≾T₁ = ∼ᵀ-≾ T₁∼T₂ in
    let g₁≾g₂ , g₂≾g₁ = ∼-≾ᵍ g₁∼g₂ in
    let S₁≾S₂ , S₂≾S₁ = ∼ᵀ-≾ S₁∼S₂
    in ≾ᴿ-[]→ T₂≾T₁ g₂≾g₁ S₁≾S₂ , ≾ᴿ-[]→ T₁≾T₂ g₁≾g₂ S₂≾S₁

∼ᵀ-≾ (∼ᵀ-Type R₁∼R₂ g₁∼g₂)
  = let R₁≾R₂ , R₂≾R₁ = ∼ᴿ-≾ R₁∼R₂ in
    let g₁≾g₂ , g₂≾g₁ = ∼-≾ᵍ g₁∼g₂
    in ≾ᵀ-Type R₁≾R₂ g₁≾g₂ , ≾ᵀ-Type R₂≾R₁ g₂≾g₁

infixl 6 _⋎ᴿ_
infixl 6 _⋏ᴿ_

infixl 6 _⋎ᵀ_
infixl 6 _⋏ᵀ_

_⋎ᴿ_ : RawType → RawType → Maybe RawType
_⋏ᴿ_ : RawType → RawType → Maybe RawType

_⋎ᵀ_ : Type → Type → Maybe Type
_⋏ᵀ_ : Type → Type → Maybe Type

Bool ⋎ᴿ Bool = just Bool
Unit ⋎ᴿ Unit = just Unit
(Ref T₁) ⋎ᴿ (Ref T₂) with T₁ ∧ᵀ T₂
... | just T = just (Ref T)
... | nothing = nothing
T₁ -[ g₁ ]→ S₁ ⋎ᴿ T₂ -[ g₂ ]→ S₂
  with T₁ ⋏ᵀ T₂
... | nothing = nothing
... | just T
  with S₁ ⋎ᵀ S₂
... | nothing = nothing
... | just S
  = just (T -[ g₁ ̃⋏ g₂ ]→ S)
_ ⋎ᴿ _ = nothing

Bool ⋏ᴿ Bool = just Bool
Unit ⋏ᴿ Unit = just Unit
(Ref T₁) ⋏ᴿ (Ref T₂) with T₁ ∧ᵀ T₂
... | just T = just (Ref T)
... | nothing = nothing
T₁ -[ g₁ ]→ S₁ ⋏ᴿ T₂ -[ g₂ ]→ S₂
  with T₁ ⋎ᵀ T₂
... | nothing = nothing
... | just T
  with S₁ ⋏ᵀ S₂
... | nothing = nothing
... | just S
  = just (T -[ g₁ ̃⋎ g₂  ]→ S)
_ ⋏ᴿ _ = nothing

R₁ ofᵀ g₁ ⋎ᵀ R₂ ofᵀ g₂ with R₁ ⋎ᴿ R₂
... | nothing = nothing
... | just R = just (R ofᵀ (g₁ ̃⋎ g₂))

R₁ ofᵀ g₁ ⋏ᵀ R₂ ofᵀ g₂ with R₁ ⋏ᴿ R₂
... | nothing = nothing
... | just R = just (R ofᵀ (g₁ ̃⋏ g₂))

joinTG : Type → GLabel → Type
joinTG (R ofᵀ g) g' = R ofᵀ (g ̃⋎ g')

⋎-≾ᴿ
  : ∀ {R₁ R₂ R}
  → R₁ ⋎ᴿ R₂ ≡ just R
  → (R₁ ≾ᴿ R) × (R₂ ≾ᴿ R)

⋏-≾ᴿ
  : ∀ {R₁ R₂ R}
  → R₁ ⋏ᴿ R₂ ≡ just R
  → (R ≾ᴿ R₁) × (R ≾ᴿ R₂)

⋎-≾ᵀ
  : ∀ {S₁ S₂ S}
  → S₁ ⋎ᵀ S₂ ≡ just S
  → (S₁ ≾ᵀ S) × (S₂ ≾ᵀ S)

⋏-≾ᵀ
  : ∀ {S₁ S₂ S}
  → S₁ ⋏ᵀ S₂ ≡ just S
  → (S ≾ᵀ S₁) × (S ≾ᵀ S₂)

⋎-≾ᴿ {Bool} {Bool} {Bool} eq = ≾ᴿ-Bool , ≾ᴿ-Bool
⋎-≾ᴿ {Unit} {Unit} {Unit} eq = ≾ᴿ-Unit , ≾ᴿ-Unit
⋎-≾ᴿ {Ref T₁} {Ref T₂} {R} eq
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with eq
... | refl
  = let T₁∼T , T₂∼T = ∧ᵀ-∼ {T₁} {T₂} T₁∧T₂≡T in
    let T₁≾T , T≾T₁ = ∼ᵀ-≾ {T₁} {T} T₁∼T in
    let T₂≾T , T≾T₂ = ∼ᵀ-≾ {T₂} {T} T₂∼T
    in ≾ᴿ-Ref T≾T₁ T₁≾T , ≾ᴿ-Ref T≾T₂ T₂≾T
⋎-≾ᴿ {T₁ -[ g₁ ]→ S₁} {T₂ -[ g₂ ]→ S₂} {R} eq
  with T₁ ⋏ᵀ T₂ in T₁⋏T₂≡T
... | nothing = case eq of λ ()
... | just T
  with S₁ ⋎ᵀ S₂ in S₁⋎S₂≡S
... | nothing = case eq of λ ()
... | just S = case eq of λ { refl →
    let T≾T₁ , T≾T₂ = ⋏-≾ᵀ {T₁} {T₂} T₁⋏T₂≡T in
    let S₁≾S , S₂≾S = ⋎-≾ᵀ {S₁} {S₂} S₁⋎S₂≡S
    in ≾ᴿ-[]→ T≾T₁ ≾-̃⋏-self S₁≾S , ≾ᴿ-[]→ T≾T₂ ≾-̃⋏-self-r S₂≾S
  }

⋏-≾ᴿ {Bool} {Bool} {Bool} eq = ≾ᴿ-Bool , ≾ᴿ-Bool
⋏-≾ᴿ {Unit} {Unit} {Unit} eq = ≾ᴿ-Unit , ≾ᴿ-Unit
⋏-≾ᴿ {Ref T₁} {Ref T₂} {R} eq
  with T₁ ∧ᵀ T₂ in T₁∧T₂≡T
... | just T
  with eq
... | refl
  = let T₁∼T , T₂∼T = ∧ᵀ-∼ {T₁} {T₂} T₁∧T₂≡T in
    let T₁≾T , T≾T₁ = ∼ᵀ-≾ {T₁} {T} T₁∼T in
    let T₂≾T , T≾T₂ = ∼ᵀ-≾ {T₂} {T} T₂∼T
    in ≾ᴿ-Ref T₁≾T T≾T₁ , ≾ᴿ-Ref T₂≾T T≾T₂
⋏-≾ᴿ {T₁ -[ g₁ ]→ S₁} {T₂ -[ g₂ ]→ S₂} {R} eq
  with T₁ ⋎ᵀ T₂ in T₁⋎T₂≡T
... | nothing = case eq of λ ()
... | just T
  with S₁ ⋏ᵀ S₂ in S₁⋏S₂≡S
... | nothing = case eq of λ ()
... | just S = case eq of λ { refl →
    let T₁≾T , T₂≾T = ⋎-≾ᵀ {T₁} {T₂} T₁⋎T₂≡T in
    let S≾S₁ , S≾S₂ = ⋏-≾ᵀ {S₁} {S₂} S₁⋏S₂≡S
    in ≾ᴿ-[]→ T₁≾T ≾-̃⋎-self S≾S₁ , ≾ᴿ-[]→ T₂≾T ≾-̃⋎-self-r S≾S₂
  }

⋎-≾ᵀ {R₁ ofᵀ g₁} {R₂ ofᵀ g₂} {T} eq
  with R₁ ⋎ᴿ R₂ in R₁⋎R₂≡R
... | nothing = case eq of λ ()
... | just R =
  let R₁≾R , R₂≾R = ⋎-≾ᴿ {R₁} {R₂} R₁⋎R₂≡R
  in case eq of λ { refl → ≾ᵀ-Type R₁≾R ≾-̃⋎-self , ≾ᵀ-Type R₂≾R ≾-̃⋎-self-r }

⋏-≾ᵀ {R₁ ofᵀ g₁} {R₂ ofᵀ g₂} {T} eq
  with R₁ ⋏ᴿ R₂ in R₁⋏R₂≡R
... | nothing = case eq of λ ()
... | just R =
  let R₁≾R , R₂≾R = ⋏-≾ᴿ {R₁} {R₂} R₁⋏R₂≡R
  in case eq of λ { refl → ≾ᵀ-Type R₁≾R ≾-̃⋏-self , ≾ᵀ-Type R₂≾R ≾-̃⋏-self-r }