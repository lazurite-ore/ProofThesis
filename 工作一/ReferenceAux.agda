open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl; <⇒≢ )
open import Data.Integer using (ℤ)
open import Data.Float using (Float)
open import Data.Fin using (Fin; punchIn; punchOut) renaming (suc to fsuc; zero to fzero; _≟_ to _≟f_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe
open import Data.Unit using (tt) renaming (⊤ to True)
open import Data.Vec
open import Data.List using (List) renaming ([] to []list; _∷_ to _∷list_)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; refl)
open import Function using (case_of_)
import Level



module ReferenceAux where

open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import OpenElement {{reference-impl}}

open import ReferenceSyntax

private
  variable
    n : ℕ

Heap = List (ℕ × Σ[ t ∈ Term 0 ] IsValue t)

∥_∥ : Heap → ℕ
∥ μ ∥ = Data.List.length μ

μ-∅ : Heap
μ-∅ = []list

infix 4 _↦_∈_

data _↦_∈_ : ℕ → Σ[ t ∈ Term 0 ] IsValue t → Heap → Set where
  Hereᵘ
    : ∀ {o m μ}
    → o ≤ ∥ μ ∥
    --------------------------------------
    → o ↦ m ∈ (o , m) ∷list μ
  Thereᵘ
    : ∀ {o o' m m' μ}
    → o ≢ o'
    → o ↦ m ∈ μ
    --------------------------------------
    → o ↦ m ∈ (o' , m') ∷list μ

∈μ→<
  : ∀ {o m μ}
  → o ↦ m ∈ μ
  ---------------------
  → o < ∥ μ ∥
∈μ→< (Hereᵘ o≤μ) = s≤s o≤μ
∈μ→< (Thereᵘ ne o∈μ) = s≤s (<⇒≤ (∈μ→< o∈μ))

infix 6 _[_↦_]
_[_↦_] : Heap → ℕ → Σ[ t ∈ Term 0 ] IsValue t → Heap
μ [ o ↦ m ] = (o , m) ∷list μ

new→↦
  : ∀ {μ m}
  → ∥ μ ∥ ↦ m ∈ μ [ ∥ μ ∥ ↦ m ]
new→↦ = Hereᵘ ≤-refl

update→↦
  : ∀ {μ o m m'}
  → o ↦ m ∈ μ
  ---------------------------
  → o ↦ m' ∈ μ [ o ↦ m' ]
update→↦ m∈μ = Hereᵘ (<⇒≤ (∈μ→< m∈μ))

∈μ-det
  : ∀ {μ o m m'}
  → o ↦ m ∈ μ
  → o ↦ m' ∈ μ
  ------------------
  → m ≡ m'
∈μ-det (Hereᵘ _) (Hereᵘ _) = refl
∈μ-det (Hereᵘ _) (Thereᵘ ne _) = ⊥-elim (ne refl)
∈μ-det (Thereᵘ ne _) (Hereᵘ _) = ⊥-elim (ne refl)
∈μ-det (Thereᵘ _ m∈μ) (Thereᵘ _ m'∈μ) = ∈μ-det m∈μ m'∈μ

HeapContext = List (ℕ × OpenElement)

Σ-∅ : HeapContext
Σ-∅ = []list

infix 4 _⦂_∈_

data _⦂_∈_ : ℕ → OpenElement → HeapContext → Set where
  Hereˢ
    : ∀ {o T Σ}
    --------------------------------------
    → o ⦂ T ∈ (o , T) ∷list Σ
  Thereˢ
    : ∀ {o o' T T' Σ}
    → o < o'
    → o ⦂ T ∈ Σ
    --------------------------------------
    → o ⦂ T ∈ (o' , T') ∷list Σ

infix 6 _[_⦂_]
  
_[_⦂_] : HeapContext → ℕ → OpenElement → HeapContext
Σ [ o ⦂ v ] = (o , v) ∷list Σ

infix 4 _⊆_
_⊆_ : HeapContext → HeapContext → Set
Σ₁ ⊆ Σ₂ =
  ∀ {o T}
  → o ⦂ T ∈ Σ₁
  --------------------------
  → o ⦂ T ∈ Σ₂

⊆-refl : ∀ {Σ} → Σ ⊆ Σ
⊆-refl o∈Σ = o∈Σ

⊆-trans
  : ∀ {Σ₁ Σ₂ Σ₃}
  → Σ₁ ⊆ Σ₂
  → Σ₂ ⊆ Σ₃
  ------------
  → Σ₁ ⊆ Σ₃
⊆-trans Σ₁⊆Σ₂ Σ₂⊆Σ₃ o∈Σ₁ = Σ₂⊆Σ₃ (Σ₁⊆Σ₂ o∈Σ₁)


Context : ℕ → Set
Context n = Vec OpenElement n

∅ : Vec OpenElement 0 
∅ = []

infix 5 _∋_⦂_
_∋_⦂_ : Context n → Fin n → OpenElement → Set
Γ ∋ x ⦂ T = Γ [ x ]= T

infixl 6 _⸴_
_⸴_ : Context n → OpenElement → Context (suc n)
Γ ⸴ T = T ∷ Γ

liftΓ : Context n → Fin (suc n) → OpenElement → Context (suc n)
liftΓ Γ fzero T = T ∷ Γ
liftΓ (S ∷ Γ) (fsuc x) T = S ∷ liftΓ Γ x T

∋-lift-refl
  : ∀ {Γ : Context n} {y S T}
  → liftΓ Γ y S ∋ y ⦂ T
  -------------------------
  → S ≡ T
∋-lift-refl {Γ = []} {y = fzero} here = refl
∋-lift-refl {Γ = T' ∷ Γ} {y = fzero} here = refl
∋-lift-refl {Γ = T' ∷ Γ} {y = fsuc y} (there ΓS∋y) = ∋-lift-refl {Γ = Γ} {y = y} ΓS∋y


singleCtx : OpenElement → Vec OpenElement 1
singleCtx T = T ∷ [] 

∋-single-in : ∀ {T} → singleCtx T ∋ fzero ⦂ T
∋-single-in = here

∈Γ-same
  : ∀ {x T T'} {Γ : Context n}
  → Γ ∋ x ⦂ T
  → Γ ∋ x ⦂ T'
  ---------------
  → T ≡ T'
∈Γ-same here here = refl
∈Γ-same (there x) (there y) = ∈Γ-same x y

∈Σ-det
  : ∀ {o T T' Σ}
  → o ⦂ T ∈ Σ
  → o ⦂ T' ∈ Σ
  ----------------------
  → T ≡ T'
∈Σ-det {o} Hereˢ Hereˢ = refl
∈Σ-det {o} Hereˢ (Thereˢ x _) = ⊥-elim (<⇒≢ x refl)
∈Σ-det {o} (Thereˢ x _) Hereˢ = ⊥-elim (<⇒≢ x refl)
∈Σ-det {o} (Thereˢ _ T∈Σ) (Thereˢ _ T'∈Σ) = ∈Σ-det T∈Σ T'∈Σ


-- preservation
--   : ∀ {Σ T t t' μ μ' }
--   → ∅ ⨾ Σ ⊢ t ⦂ T
--   → μ ∣ t ⟶ μ' ∣ t'
--   ---------------------------
--   → ∅ ⨾ Σ ⊢ t' ⦂ T
-- preservation ⊢t step-add-int = {!   !}
-- preservation ⊢t step-add-float = {!   !}
-- preservation ⊢t step-add-int-float = {!   !}
-- preservation ⊢t step-add-float-int = {!   !}
-- preservation ⊢t (step-β x) = {!   !}
-- preservation ⊢t (step-β-cast x x₁) = {!   !}
-- preservation ⊢t (step-ref val) = {!   !}
-- preservation ⊢t (step-deref x) = {!   !}
-- preservation ⊢t (step-deref-cast x) = {!   !}
-- preservation ⊢t (step-assign val x) = {!   !}
-- preservation ⊢t (step-assign-cast val x) = {!   !}
-- preservation ⊢t (step-cast val x) = {!   !}
-- preservation ⊢t (step-ctx t⟶t') = {!   !}
-- preservation ⊢t step-err = {!   !}

-- infix 4 _∣_⇓_∣_

-- data _∣_⇓_∣_ : Heap → Term 0 → Heap → ∃[ v ] IsValue v → Set where
  
--   ⇓-value
--     : ∀ {μ : Heap} {t}
--     → (val : IsValue t)
--     ----------------------------------------------------------
--     → μ ∣ t ⇓ μ ∣ (t , val)
  
--   ⇓-app
--     : ∀ {μ μ₁ μ₂ μ₃ : Heap} {t₁ t₂ v v₁ : Term 0} {t T} {val : IsValue v} {valλ : IsValue (tm-lam T t)} {val₁ : IsValue v₁}
--     → μ  ∣ t₁ ⇓ μ₁ ∣ (tm-lam T t , valλ)
--     → μ₁ ∣ t₂ ⇓ μ₂ ∣ (v , val)
--     → μ₂ ∣ (t [ fzero ≔ v ]) ⇓ μ₃ ∣ (v₁ , val₁)
--     ----------------------------------------------
--     → μ ∣ tm-app t₁ t₂ ⇓ μ₃ ∣ (v₁ , val₁)
   
--   ⇓-app-cast
--     : ∀ {μ μ₁ μ₂ μ₃ : Heap} {t₁ t₂ v v₁ v₂ v₃ : Term 0} {t T P Parg Pret} {val : IsValue v} {valλ : IsValue (tm-cast (tm-lam T t) P)} {val₁ : IsValue v₁} {val₂ : IsValue v₂} {val₃ : IsValue v₃}
--     → get-func-cast P ≡ just (Parg , Pret)
--     → μ  ∣ t₁ ⇓ μ₁ ∣ (tm-cast (tm-lam T t) P , valλ)
--     → μ₁ ∣ t₂ ⇓ μ₂ ∣ (v , val)
--     → cast-value Parg v val ≡ just (v₁ , val₁)
--     → μ₂ ∣ (t [ fzero ≔ v₁ ]) ⇓ μ₃ ∣ (v₂ , val₂)
--     → cast-value Pret v₂ val₂ ≡ just (v₃ , val₃)
--     ----------------------------------------------
--     → μ ∣ tm-app t₁ t₂ ⇓ μ₃ ∣ (v₃ , val₃)
  
  -- ⇓-binary
  --   : ∀ {μ μ₁ μ₂ μ₃ : Heap} 
  --     {t₁ t₂ : Term 0} {v₁ v₂ v : Term 0} {op : Op}
  --     {val₁ : IsValue v₁} {val₂ : IsValue v₂} {val : IsValue v}
  --   → μ ∣ t₁ ⇓ μ₁ , (v₁ , val₁)
  --   → μ₁ ∣ t₂ ⇓ μ₂ , (v₂ , val₂)
  --   → μ₂ ∣ tm-binary v₁ op v₂ ⇓ μ₃ ∣ (v , val)
  --   ----------------------------------------------------
  --   → μ ∣ tm-binary t₁ op t₂ ⇓ μ₃ ∣ (v , val)
  
  -- ⇓-binary-add-int
  --   : ∀ {μ : Heap} {z₁ z₂ z₃ : ℤ}
  --   → prim-add-int z₁ z₂ ≡ just z₃
  --   ----------------------------------------------------------------
  --   → μ ∣ tm-binary (tm-int z₁) op-add (tm-int z₂) ⇓ μ ∣ (tm-int z₃ , v-int z₃)
  
  -- ⇓-binary-mul-int
  --   : ∀ {μ : Heap} {z₁ z₂ z₃ : ℤ}
  --   → prim-mul-int z₁ z₂ ≡ just z₃
  --   ----------------------------------------------------------------
  --   → μ ∣ tm-binary (tm-int z₁) op-mul (tm-int z₂) ⇓ μ ∣ (tm-int z₃ , v-int z₃)
  
  -- ⇓-binary-add-float
  --   : ∀ {μ : Heap} {f₁ f₂ f₃ : Float}
  --   → prim-add-float f₁ f₂ ≡ just f₃
  --   ------------------------------------------------------------------
  --   → μ ∣ tm-binary (tm-float f₁) op-add (tm-float f₂) ⇓ μ ∣ (tm-float f₃ , v-float f₃)
  
  -- ⇓-binary-mul-float
  --   : ∀ {μ : Heap} {f₁ f₂ f₃ : Float}
  --   → prim-mul-float f₁ f₂ ≡ just f₃
  --   ------------------------------------------------------------------
  --   → μ ∣ tm-binary (tm-float f₁) op-mul (tm-float f₂) ⇓ μ ∣ (tm-float f₃ , v-float f₃)
  
  -- ⇓-ref
  --   : ∀ {μ : Heap} {t : Term 0} {v : Term 0}
  --     {val : IsValue v} {o : ℕ}
  --   → μ ∣ t ⇓ μ , (v , val)
  --   → o ≡ length μ
  --   → let μ' = (o , v , val) ∷list μ
  --     -------------------------------------------------
  --     in μ ∣ tm-ref t ⇓ μ' ∣ (tm-ptr o , v-ptr o)
  
  -- ⇓-deref
  --   : ∀ {μ : Heap} {t : Term 0} {o : ℕ} {v : Term 0}
  --     {val : IsValue v}
  --   → μ ∣ t ⇓ μ , (tm-ptr o , v-ptr o)
  --   → lookup-heap μ o ≡ just (v , val)
  --   --------------------------------------
  --   → μ ∣ tm-deref t ⇓ μ ∣ (v , val)
  
  -- ⇓-assign
  --   : ∀ {μ : Heap} {t₁ t₂ : Term 0} {o : ℕ} {v₂ : Term 0}
  --     {val₂ : IsValue v₂}
  --   → μ ∣ t₁ ⇓ μ , (tm-ptr o , v-ptr o)
  --   → μ ∣ t₂ ⇓ μ , (v₂ , val₂)
  --   → let μ' = update-heap μ o v₂
  --   -----------------------------------------------------
  --     in μ ∣ tm-assign t₁ t₂ ⇓ μ' ∣ (tm-unit , v-unit)
  
  -- ⇓-cast
  --   : ∀ {μ : Heap} {t : Term 0} {v : Term 0} {w : Term 0}
  --     {bval : IsBaseValue v} {val : IsValue w} {p : PPair}
  --   → μ ∣ t ⇓ μ , (v , v-base bval)
  --   → apply-cast v p ≡ just w
  --   --------------------------------------
  --   → μ ∣ tm-cast t p ⇓ μ ∣ (w , val)
  
  -- ⇓-cast-value
  --   : ∀ {μ : Heap} {v : Term 0} {p : PPair}
  --     {val : IsValue v}
  --   → apply-cast-value v p ≡ just v
  --   ------------------------------------------
  --   → μ ∣ tm-cast v p ⇓ μ ∣ (v , val)