open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; _≢_)


open import Common

open import Label.SecurityLattice
open import Common

module GradualGuarantee.Precision
  {{ 𝓛 : Lattice }}
  where

open import Type.Type
open import Type.Context
open import Type.Precision
open import Label.PLabel
open import Label.Precision
open import Coercion.CLabel
open import Coercion.Coercion
open import Coercion.Precision
open import CastCalculus.HeapContext
open import CastCalculus.Syntax
open import CastCalculus.Heap
open import CastCalculus.Typing
open import CastCalculus.HeapTyping

private
  variable
    n : ℕ

infix 4 _⨾_∣_⨾_∣_⨾_⊢_⊑_⦂_⊑_
infix 4 _⨾_∣_⨾_⊢_⊑ᵛ_⦂_⊑_
infix 4 _⨾_∣_⨾_⊢_⊑ʳ_⦂_⊑_

data _⨾_∣_⨾_∣_⨾_⊢_⊑_⦂_⊑_ : (Γ Γ' : Context n) (Σ Σ' : HeapContext) (gc gc' : GLabel) (t t' : Term n) (T T' : Type) → Set
data _⨾_∣_⨾_⊢_⊑ᵛ_⦂_⊑_ : (Γ Γ' : Context n) (Σ Σ' : HeapContext) (v v' : Value n) (T T' : Type) → Set
data _⨾_∣_⨾_⊢_⊑ʳ_⦂_⊑_ : (Γ Γ' : Context n) (Σ Σ' : HeapContext) (r r' : RawValue n) (R R' : RawType) → Set


data _⨾_∣_⨾_∣_⨾_⊢_⊑_⦂_⊑_ where
  ⊑'-var
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' x}
    → Γ ∋ x ⦂ T
    → Γ' ∋ x ⦂ T'
    ---------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-var x ⊑ tm-var x ⦂ T ⊑ T'

  ⊑'-val
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' v v'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
    ---------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-val v ⊑ tm-val v' ⦂ T ⊑ T'
  
  ⊑'-app
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' S S' g g' t t' s s'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ S -[ gc ̃⋎ g ]→ T ofᵀ g ⊑ S' -[ gc' ̃⋎ g' ]→ T' ofᵀ g'
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ s ⊑ s' ⦂ S ⊑ S'
    ---------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-app t s ⊑ tm-app t' s' ⦂ joinTG T g ⊑ joinTG T' g'

  ⊑'-binary
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' g g' g₁ g₁' t t' s s' op}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ Bool ofᵀ g ⊑ Bool ofᵀ g'
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ s ⊑ s' ⦂ Bool ofᵀ g₁ ⊑ Bool ofᵀ g₁'
    ------------------------------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-binary t op s ⊑ tm-binary t' op s' ⦂ Bool ofᵀ g ̃⋎ g₁ ⊑ Bool ofᵀ g' ̃⋎ g₁'
  
  ⊑'-if
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' t t' s₁ s₁' s₂ s₂' S S' g g'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ Bool ofᵀ g ⊑ Bool ofᵀ g'
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ̃⋎ g ⨾ gc' ̃⋎ g' ⊢ s₁ ⊑ s₁' ⦂ S ⊑ S'
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ̃⋎ g ⨾ gc' ̃⋎ g' ⊢ s₂ ⊑ s₂' ⦂ S ⊑ S'
    --------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-if t s₁ s₂ ⊑ tm-if t' s₁' s₂' ⦂ joinTG S g ⊑ joinTG S' g'

  ⊑'-assign
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' g g' g₁ g₁' R R' t t' s s' P P'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ Ref (R ofᵀ g₁) ofᵀ g ⊑ Ref (R' ofᵀ g₁') ofᵀ g'
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ s ⊑ s' ⦂ R ofᵀ g₁ ⊑ R' ofᵀ g₁'
    → gc ≾ g₁
    → g ≾ g₁
    → gc' ≾ g₁'
    → g' ≾ g₁'
    ----------------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-assign t s P ⊑ tm-assign t' s' P' ⦂ Unit ofᵀ l ⊥ ⊑ Unit ofᵀ l ⊥
  
  ⊑'-ref
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' ℓ R R' t t' P P'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ R ofᵀ l ℓ ⊑ R' ofᵀ l ℓ
    → gc ≾ l ℓ
    → gc' ≾ l ℓ
    -------------------------------------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-ref (R ofᵀ l ℓ) t P ⊑ tm-ref (R' ofᵀ l ℓ) t' P' ⦂ Ref (R ofᵀ l ℓ) ofᵀ l ⊥ ⊑ Ref (R' ofᵀ l ℓ) ofᵀ l ⊥
  
  ⊑'-deref
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' g g' t t'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ Ref T ofᵀ g ⊑ Ref T' ofᵀ g'
    ------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-deref t ⊑ tm-deref t' ⦂ joinTG T g ⊑ joinTG T' g'

  ⊑'-cast
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' S S' s s' 𝐜 𝐜'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ s ⊑ s' ⦂ S ⊑ S'
    → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ S ⇒ T ⊑ S' ⇒ T'
    --------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-cast s 𝐜 ⊑ tm-cast s' 𝐜' ⦂ T ⊑ T'

  ⊑'-let
    : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' T T' S S' s s' t t'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
    → Γ ⸴ T ⨾ Γ' ⸴ T' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ s ⊑ s' ⦂ S ⊑ S'
    ------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ tm-let t s ⊑ tm-let t' s' ⦂ S ⊑ S'

data _⨾_∣_⨾_⊢_⊑ᵛ_⦂_⊑_ where
  ⊑ᵛ-value
    : ∀ {Γ Γ' : Context n} {Σ Σ' R R' r r' p p' g g'}
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r ⊑ʳ r' ⦂ R ⊑ R'
    → ⊢ p ⊑ᵖ p' ⦂ g ⊑ᵍ g'
    --------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r of p ⊑ᵛ r' of p' ⦂ R ofᵀ g ⊑ R' ofᵀ g'
  
data _⨾_∣_⨾_⊢_⊑ʳ_⦂_⊑_ where
  ⊑ʳ-unit
    : ∀ {Γ Γ' : Context n} {Σ Σ'}
    -----------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r-unit ⊑ʳ r-unit ⦂ Unit ⊑ Unit
  
  ⊑ʳ-bool
    : ∀ {Γ Γ' : Context n} {Σ Σ' b}
    -------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r-bool b ⊑ʳ r-bool b ⦂ Bool ⊑ Bool
  
  ⊑ʳ-ptr
    : ∀ {Γ Γ' : Context n} {Σ Σ' o R R' ℓ cin cout cin' cout' T T'}
    → o ⦂ R ofᵀ l ℓ ∈ Σ
    → o ⦂ R' ofᵀ l ℓ ∈ Σ'
    → ⊢ cin ⊑𝐜 cin' ⦂ T ⇒ R ofᵀ l ℓ ⊑ T' ⇒ R' ofᵀ l ℓ
    → ⊢ cout ⊑𝐜 cout' ⦂ R ofᵀ l ℓ ⇒ T ⊑ R' ofᵀ l ℓ ⇒ T'
    ------------------------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r-ptr o ℓ cin cout ⊑ʳ r-ptr o ℓ cin' cout' ⦂ Ref T ⊑ Ref T'
  
  ⊑ʳ-lam
    : ∀ {Γ Γ' : Context n} {Σ Σ' carg cret carg' cret' c c' T₁ T₂ T₁' T₂' S₁ S₂ S₁' S₂' g₁ g₂ g₁' g₂' s s'}
    → ⊢ c ⊑ᶜ c' ⦂ g₂ ⇒ g₁ ⊑ g₂' ⇒ g₁'
    → Γ ⸴ T₁ ⨾ Γ' ⸴ T₁' ∣ Σ ⨾ Σ' ∣ g₁ ⨾ g₁' ⊢ s ⊑ s' ⦂ S₁ ⊑ S₁'
    → ⊢ carg ⊑𝐜 carg' ⦂ T₂ ⇒ T₁ ⊑ T₂' ⇒ T₁'
    → ⊢ cret ⊑𝐜 cret' ⦂ S₁ ⇒ S₂ ⊑ S₁' ⇒ S₂'
    ------------------------------------------------------------------------------------------------------------
    → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r-lam c T₁ s carg cret ⊑ʳ r-lam c' T₁' s' carg' cret' ⦂ T₂ -[ g₂ ]→ S₂ ⊑ T₂' -[ g₂' ]→ S₂'

⊑-relax
  : ∀ {Γ Γ' : Context n} {Σ Σ' Σ₁ Σ₁' gc gc' t t' T T'}
  → Σ ⊆ Σ₁
  → Σ' ⊆ Σ₁'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  -------------------------------------------------
  → Γ ⨾ Γ' ∣ Σ₁ ⨾ Σ₁' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'

⊑ᵛ-relax
  : ∀ {Γ Γ' : Context n} {Σ Σ' Σ₁ Σ₁' v v' T T'}
  → Σ ⊆ Σ₁
  → Σ' ⊆ Σ₁'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  ---------------------------------------
  → Γ ⨾ Γ' ∣ Σ₁ ⨾ Σ₁' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'

⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-var x∈Γ x∈Γ') = ⊑'-var x∈Γ x∈Γ'
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-val v⊑v') = ⊑'-val (⊑ᵛ-relax Σ⊆Σ₁ Σ'⊆Σ₁' v⊑v')
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-app t⊑t' s⊑s') = ⊑'-app (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s⊑s')
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-binary t⊑t' s⊑s') = ⊑'-binary (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s⊑s')
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-if t⊑t' s₁⊑s₁' s₂⊑s₂') = ⊑'-if (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s₁⊑s₁') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s₂⊑s₂')
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-assign t⊑t' s⊑s' gc≾ g≾ gc≾' g≾') = ⊑'-assign (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s⊑s') gc≾ g≾ gc≾' g≾'
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-ref t⊑t' gc≾ gc'≾) = ⊑'-ref (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') gc≾ gc'≾
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-deref t⊑t') = ⊑'-deref (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t')
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-cast t⊑t' 𝐜⊑𝐜') = ⊑'-cast (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') 𝐜⊑𝐜'
-- ⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-cast-pc t⊑t' c⊑c') = ⊑'-cast-pc (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') c⊑c'
⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-let t⊑t' s⊑s') = ⊑'-let (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' s⊑s')
-- ⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-prot t⊑t' ⊢p⊑p') = ⊑'-prot (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') ⊢p⊑p'
-- ⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑'-error ⊢t' T⊑T') = ⊑'-error (relax-Σ ⊢t' Σ'⊆Σ₁') T⊑T'

⊑ᵛ-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑ᵛ-value ⊑ʳ-unit p⊑p') = ⊑ᵛ-value ⊑ʳ-unit p⊑p'
⊑ᵛ-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑ᵛ-value ⊑ʳ-bool p⊑p') = ⊑ᵛ-value ⊑ʳ-bool p⊑p'
⊑ᵛ-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) p⊑p')
  = ⊑ᵛ-value (⊑ʳ-ptr (Σ⊆Σ₁ o∈Σ) (Σ'⊆Σ₁' o∈Σ') ⊑in ⊑out) p⊑p'
⊑ᵛ-relax Σ⊆Σ₁ Σ'⊆Σ₁' (⊑ᵛ-value (⊑ʳ-lam ⊑gc t⊑t' ⊑arg ⊑ret) p⊑p')
  = ⊑ᵛ-value (⊑ʳ-lam ⊑gc (⊑-relax Σ⊆Σ₁ Σ'⊆Σ₁' t⊑t') ⊑arg ⊑ret) p⊑p'



⊑ᵛ-join
  : ∀ {Γ Γ' : Context n} {Σ Σ' r r' p p' p₁ p₁' T T' g g'}
  → ⊢ p₁ ⊑ᵖ p₁' ⦂ g ⊑ᵍ g'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r of p ⊑ᵛ r' of p' ⦂ T ⊑ T'
  -----------------------------------------------------------------------------------------------
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r of (p ⊔ p₁) ⊑ᵛ r' of (p' ⊔ p₁') ⦂ joinTG T g ⊑ joinTG T' g'
⊑ᵛ-join (⊢-⊑ᵖ-⊑ᵍ x₂ x₃ x₄) (⊑ᵛ-value x (⊢-⊑ᵖ-⊑ᵍ x₁ x₅ x₆)) = ⊑ᵛ-value x (⊢-⊑ᵖ-⊑ᵍ (⊢-⊔-̃⋎ x₁ x₂) (⊢-⊔-̃⋎ x₅ x₃) (⊔⊑ᵖ⊔ x₆ x₄)) 