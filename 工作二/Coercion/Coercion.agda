open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Common

open import Label.SecurityLattice


module Coercion.Coercion {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import Label.Precision
open import Coercion.CLabel
  
data Coercion : Set

data RawCoercion : Set where
  CUnit : RawCoercion
  CBool : RawCoercion
  CRef : Coercion → Coercion → RawCoercion
  CLam : Coercion → CLabel → Coercion → RawCoercion

data Coercion where
  _ofᶜ_ : RawCoercion → CLabel → Coercion

infix 4 ⊢C_⦂_⇒_

infix 4 ⊢𝐜_⦂_⇒_

data ⊢𝐜_⦂_⇒_ : Coercion → Type → Type → Set

data ⊢C_⦂_⇒_ : RawCoercion → RawType → RawType → Set where
  t-cunit
    ----------------------------
    : ⊢C CUnit ⦂ Unit ⇒ Unit
  t-cbool
    ----------------------------
    : ⊢C CBool ⦂ Bool ⇒ Bool
  t-cref
    : ∀ {cin cout S T}
    → ⊢𝐜 cin ⦂ S ⇒ T
    → ⊢𝐜 cout ⦂ T ⇒ S
    --------------------------------------
    → ⊢C CRef cin cout ⦂ Ref T ⇒ Ref S
  t-clam
    : ∀ {carg cret c T T' S S' gc gc'}
    → ⊢𝐜 carg ⦂ T' ⇒ T
    → ⊢ c ⦂ gc' ⇒ gc
    → ⊢𝐜 cret ⦂ S ⇒ S'
    ----------------------------------------------------------
    → ⊢C CLam carg c cret ⦂ T -[ gc ]→ S ⇒ T' -[ gc' ]→ S'

data ⊢𝐜_⦂_⇒_ where
  t-coe
    : ∀ {C R R' c g g'}
    → ⊢C C ⦂ R ⇒ R'
    → ⊢ c ⦂ g ⇒ g'
    -------------------------------------
    → ⊢𝐜 C ofᶜ c ⦂ R ofᵀ g ⇒ R' ofᵀ g'

infix 4 _⨾C_⇒_

infix 4 _⨾𝐜_⇒_

data _⨾𝐜_⇒_ : Coercion → Coercion → Coercion → Set

data _⨾C_⇒_ : RawCoercion → RawCoercion → RawCoercion → Set where
  ⨾C-Unit
    ---------------------------
    : CUnit ⨾C CUnit ⇒ CUnit
  
  ⨾C-Bool
    ---------------------------
    : CBool ⨾C CBool ⇒ CBool
  
  ⨾C-Ref
    : ∀ {cin₁ cout₁ cin₂ cout₂ cin₃ cout₃}
    → cin₂ ⨾𝐜 cin₁ ⇒ cin₃
    → cout₁ ⨾𝐜 cout₂ ⇒ cout₃
    ----------------------------------------------------------
    → CRef cin₁ cout₁ ⨾C CRef cin₂ cout₂ ⇒ CRef cin₃ cout₃
  
  ⨾C-Lam
    : ∀ {carg₁ cret₁ carg₂ cret₂ carg₃ cret₃ c₁ c₂ c₃}
    → carg₂ ⨾𝐜 carg₁ ⇒ carg₃
    → c₂ ⨾c c₁ ⇒ c₃
    → cret₁ ⨾𝐜 cret₂ ⇒ cret₃
    -------------------------------------------------------------------
    → CLam carg₁ c₁ cret₁ ⨾C CLam carg₂ c₂ cret₂ ⇒ CLam carg₃ c₃ cret₃
  
data _⨾𝐜_⇒_ where
  ⨾𝐜-coe
    : ∀ {C₁ C₂ C₃ c₁ c₂ c₃}
    → C₁ ⨾C C₂ ⇒ C₃
    → c₁ ⨾c c₂ ⇒ c₃
    ----------------------------------------
    → C₁ ofᶜ c₁ ⨾𝐜 C₂ ofᶜ c₂ ⇒ C₃ ofᶜ c₃

to-coe : {T S : Type} → T ≾ᵀ S → BlameLabel → Coercion
to-coe (≾ᵀ-Type ≾ᴿ-Bool ≾g) P = CBool ofᶜ to-coe-g ≾g P
to-coe (≾ᵀ-Type ≾ᴿ-Unit ≾g) P = CUnit ofᶜ to-coe-g ≾g P
to-coe (≾ᵀ-Type (≾ᴿ-Ref ≾T ≾S) ≾g) P = CRef (to-coe ≾T P) (to-coe ≾S P) ofᶜ to-coe-g ≾g P
to-coe (≾ᵀ-Type (≾ᴿ-[]→ ≾T ≾g' ≾S) ≾g) P = CLam (to-coe ≾T P) (to-coe-g ≾g' P) (to-coe ≾S P) ofᶜ to-coe-g ≾g P

to-coe-1 : Type → BlameLabel → Coercion
to-coe-1 T P = to-coe {T} ≾ᵀ-refl P

⊢to-coe
  : ∀ {T S} {P} (T≾S : T ≾ᵀ S)
  -----------------------------
  → ⊢𝐜 to-coe T≾S P ⦂ T ⇒ S
⊢to-coe {P = P} (≾ᵀ-Type ≾ᴿ-Bool ≾g) = t-coe t-cbool (⊢to-coe-g ≾g) 
⊢to-coe {P = P} (≾ᵀ-Type ≾ᴿ-Unit ≾g) = t-coe t-cunit (⊢to-coe-g ≾g)
⊢to-coe {P = P} (≾ᵀ-Type (≾ᴿ-Ref ≾T ≾S) ≾g) = t-coe (t-cref (⊢to-coe ≾T) (⊢to-coe ≾S)) (⊢to-coe-g ≾g)
⊢to-coe {P = P} (≾ᵀ-Type (≾ᴿ-[]→ ≾T ≾g' ≾S) ≾g) = t-coe (t-clam (⊢to-coe ≾T) (⊢to-coe-g ≾g') (⊢to-coe ≾S)) (⊢to-coe-g ≾g)

⊢to-coe-1
  : ∀ {T} {P}
  -----------------------------
  → ⊢𝐜 to-coe-1 T P ⦂ T ⇒ T
⊢to-coe-1 {T} {P} = ⊢to-coe {T} ≾ᵀ-refl

t-⨾C
  : ∀ {C C' C'' R₁ R₂ R₃ R₄}
  → ⊢C C ⦂ R₁ ⇒ R₂
  → ⊢C C' ⦂ R₃ ⇒ R₄
  → C ⨾C C' ⇒ C''
  --------------------
  → ⊢C C'' ⦂ R₁ ⇒ R₄

t-⨾𝐜
  : ∀ {𝐜 𝐜' 𝐜'' T₁ T₂ T₃ T₄}
  → ⊢𝐜 𝐜 ⦂ T₁ ⇒ T₂
  → ⊢𝐜 𝐜' ⦂ T₃ ⇒ T₄
  → 𝐜 ⨾𝐜 𝐜' ⇒ 𝐜''
  --------------------
  → ⊢𝐜 𝐜'' ⦂ T₁ ⇒ T₄

t-⨾C t-cunit t-cunit ⨾C-Unit = t-cunit
t-⨾C t-cbool t-cbool ⨾C-Bool = t-cbool
t-⨾C (t-cref ⊢cin ⊢cout) (t-cref ⊢cin' ⊢cout') (⨾C-Ref ⨾in ⨾out) = t-cref (t-⨾𝐜 ⊢cin' ⊢cin ⨾in) (t-⨾𝐜 ⊢cout ⊢cout' ⨾out)
t-⨾C (t-clam ⊢arg ⊢c ⊢ret) (t-clam ⊢arg' ⊢c' ⊢ret') (⨾C-Lam ⨾arg ⨾c ⨾ret) = t-clam (t-⨾𝐜 ⊢arg' ⊢arg ⨾arg) (t-⨾c ⊢c' ⊢c ⨾c) (t-⨾𝐜 ⊢ret ⊢ret' ⨾ret)

t-⨾𝐜 (t-coe ⊢C ⊢c) (t-coe ⊢C' ⊢c') (⨾𝐜-coe ⨾C ⨾c) = t-coe (t-⨾C ⊢C ⊢C' ⨾C) (t-⨾c ⊢c ⊢c' ⨾c)

⨾C-det
  : ∀ {C C' C₁ C₂}
  → C ⨾C C' ⇒ C₁
  → C ⨾C C' ⇒ C₂
  -----------------
  → C₁ ≡ C₂

⨾𝐜-det
  : ∀ {𝐜 𝐜' 𝐜₁ 𝐜₂}
  → 𝐜 ⨾𝐜 𝐜' ⇒ 𝐜₁
  → 𝐜 ⨾𝐜 𝐜' ⇒ 𝐜₂
  -----------------
  → 𝐜₁ ≡ 𝐜₂

⨾C-det ⨾C-Unit ⨾C-Unit = refl
⨾C-det ⨾C-Bool ⨾C-Bool = refl
⨾C-det (⨾C-Ref x x₁) (⨾C-Ref x₂ x₃)
  with ⨾𝐜-det x x₂ | ⨾𝐜-det x₁ x₃
... | refl | refl = refl
⨾C-det (⨾C-Lam x x₁ x₂) (⨾C-Lam x₃ x₄ x₅)
  with ⨾𝐜-det x x₃ | ⨾c-det x₁ x₄ | ⨾𝐜-det x₂ x₅
... | refl | refl | refl = refl

⨾𝐜-det (⨾𝐜-coe x x₁) (⨾𝐜-coe x₂ x₃)
  with ⨾C-det x x₂ | ⨾c-det x₁ x₃
... | refl | refl = refl

⨾𝐜-progress
  : ∀ {𝐜 𝐜' T T' T''}
  → ⊢𝐜 𝐜 ⦂ T ⇒ T'
  → ⊢𝐜 𝐜' ⦂ T' ⇒ T''
  ----------------------------------------------
  → ∃[ 𝐜'' ] 𝐜 ⨾𝐜 𝐜' ⇒ 𝐜'' × ⊢𝐜 𝐜'' ⦂ T ⇒ T''

⨾C-progress
  : ∀ {C C' R R' R''}
  → ⊢C C ⦂ R ⇒ R'
  → ⊢C C' ⦂ R' ⇒ R''
  -----------------------------------------------
  → ∃[ C'' ] C ⨾C C' ⇒ C'' × ⊢C C'' ⦂ R ⇒ R''
⨾C-progress t-cunit t-cunit = _ , ⨾C-Unit , t-cunit
⨾C-progress t-cbool t-cbool = _ , ⨾C-Bool , t-cbool
⨾C-progress (t-cref ⊢in ⊢out) (t-cref ⊢in' ⊢out')
  with ⨾𝐜-progress ⊢in' ⊢in | ⨾𝐜-progress ⊢out ⊢out'
... | _ , mg , ⊢in'' | _ , mg' , ⊢out''
  = _ , ⨾C-Ref mg mg' , t-cref ⊢in'' ⊢out''
⨾C-progress (t-clam ⊢arg ⊢c ⊢ret) (t-clam ⊢arg' ⊢c' ⊢ret')
  with ⨾𝐜-progress ⊢arg' ⊢arg | ⨾𝐜-progress ⊢ret ⊢ret' | merge-progress ⊢c' ⊢c
... | _ , mg , ⊢arg'' | _ , mg' , ⊢ret'' | _ , mgc , ⊢c''
  = _ , ⨾C-Lam mg mgc mg' , t-clam ⊢arg'' ⊢c'' ⊢ret''

⨾𝐜-progress (t-coe ⊢C ⊢c) (t-coe ⊢C' ⊢c')
  with ⨾C-progress ⊢C ⊢C' | merge-progress ⊢c ⊢c'
... | _ , mg , ⊢C'' | _ , mg' , ⊢c''
  = _ , ⨾𝐜-coe mg mg' , t-coe ⊢C'' ⊢c''



⊢𝐜-det
  : ∀ {𝐜 T₁ T₂ T₃ T₄}
  → ⊢𝐜 𝐜 ⦂ T₁ ⇒ T₂
  → ⊢𝐜 𝐜 ⦂ T₃ ⇒ T₄
  -------------------------
  → T₁ ≡ T₃ × T₂ ≡ T₄

⊢C-det
  : ∀ {C R₁ R₂ R₃ R₄}
  → ⊢C C ⦂ R₁ ⇒ R₂
  → ⊢C C ⦂ R₃ ⇒ R₄
  -------------------------
  → R₁ ≡ R₃ × R₂ ≡ R₄

⊢C-det t-cunit t-cunit = refl , refl 
⊢C-det t-cbool t-cbool = refl , refl
⊢C-det (t-cref x x₁) (t-cref x₂ x₃)
  with ⊢𝐜-det x x₂
... | refl , refl = refl , refl
⊢C-det (t-clam x x₁ x₂) (t-clam x₃ x₄ x₅)
  with ⊢𝐜-det x x₃ | ⊢c-det x₁ x₄ | ⊢𝐜-det x₂ x₅
... | refl , refl | refl , refl | refl , refl = refl , refl

⊢𝐜-det (t-coe x x₁) (t-coe x₂ x₃)
  with ⊢C-det x x₂ | ⊢c-det x₁ x₃
... | refl , refl | refl , refl = refl , refl


