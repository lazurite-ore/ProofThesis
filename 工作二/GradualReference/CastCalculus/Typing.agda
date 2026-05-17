open import Data.Nat using (ℕ; suc)
open import Data.Maybe
open import Data.Vec
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin; punchOut) renaming (zero to fzero; suc to fsuc; _≟_ to _≟ᶠ_)
open import Data.Product using (∃-syntax; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Label.SecurityLattice

module GradualReference.CastCalculus.Typing
  {{𝓛 : Lattice}}
  where

open import Type.Type
open import Label.PLabel
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.Substitution


private
  variable n : ℕ

infix 4 _⨾_⨾_⊢_⦂_

data _⨾_⨾_⊢_⦂_ : Context n → HeapContext → GLabel → Term n → Type → Set where
  
  t-var
    : ∀ {Γ : Context n} {Σ gc x T}
    → Γ ∋ x ⦂ T
    ---------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-var x ⦂ T
  
  t-bool
    : ∀ {Γ : Context n} {Σ gc b p g}
    → ⊢ p ⦂ g
    --------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r-bool b of p) ⦂ Bool ofᵀ g
  
  t-unit
    : ∀ {Γ : Context n} {Σ gc p g}
    → ⊢ p ⦂ g
    --------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r-unit of p) ⦂ Unit ofᵀ g
  
  t-ptr
    : ∀ {Γ : Context n} {Σ gc o R cin cout p g g' T}
    → o ⦂ R ofᵀ g' ∈ Σ
    → ⊢𝐜 cin ⦂ T ⇒ R ofᵀ g'
    → ⊢𝐜 cout ⦂ R ofᵀ g' ⇒ T
    → ⊢ p ⦂ g
    -----------------------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r-ptr o g' cin cout of p) ⦂ Ref T ofᵀ g

  t-lam
    : ∀ {Γ : Context n} {Σ gc gc' gc'' g T T' S S' s p c carg cret}
    → Γ ⸴ T ⨾ Σ ⨾ gc ⊢ s ⦂ S
    → ⊢𝐜 carg ⦂ T' ⇒ T
    → ⊢ c ⦂ gc' ⇒ gc
    → ⊢𝐜 cret ⦂ S ⇒ S'
    → ⊢ p ⦂ g
    ------------------------------------------------------------------------------
    → Γ ⨾ Σ ⨾ gc'' ⊢ tm-val (r-lam c T s carg cret of p) ⦂ T' -[ gc' ]→ S' ofᵀ g

  -- t-prot
  --   : ∀ {Γ : Context n} {Σ gc g t p T}
  --   → ⊢ p ⦂ g
  --   → Γ ⨾ Σ ⨾ gc ̃⋎ g ⊢ t ⦂ T
  --   -----------------------------------------------
  --   → Γ ⨾ Σ ⨾ gc ⊢ tm-prot p t ⦂ joinTG T g 

  t-binary
    : ∀ {Γ : Context n} {Σ gc t s op g g'}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ Bool ofᵀ g
    → Γ ⨾ Σ ⨾ gc ⊢ s ⦂ Bool ofᵀ g'
    ---------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-binary t op s ⦂ Bool ofᵀ g ̃⋎ g'

  t-app
    : ∀ {Γ : Context n} {Σ gc t s T S g}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ S -[ gc ̃⋎ g ]→ T ofᵀ g
    → Γ ⨾ Σ ⨾ gc ⊢ s ⦂ S
    -------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-app t s ⦂ joinTG T g

  t-if
    : ∀ {Γ : Context n} {Σ gc t s₁ s₂ S g}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ Bool ofᵀ g
    → Γ ⨾ Σ ⨾ gc  ̃⋎ g ⊢ s₁ ⦂ S
    → Γ ⨾ Σ ⨾ gc  ̃⋎ g ⊢ s₂ ⦂ S
    ---------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-if t s₁ s₂ ⦂ joinTG S g
  
  t-assign
    : ∀ {Γ : Context n} {Σ gc t s g g' R P}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ Ref (R ofᵀ g') ofᵀ g
    → Γ ⨾ Σ ⨾ gc ⊢ s ⦂ (R ofᵀ g')
    → gc ≾ g'
    → g ≾ g'
    ---------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-assign t s P ⦂ Unit ofᵀ l ⊥
  
  t-ref
    : ∀ {Γ : Context n} {Σ gc R g t P}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ R ofᵀ g
    → gc ≾ g
    --------------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-ref (R ofᵀ g) t P ⦂ Ref (R ofᵀ g) ofᵀ l ⊥

  t-deref
    : ∀ {Γ : Context n} {Σ gc t T g}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ Ref T ofᵀ g
    ---------------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-deref t ⦂ joinTG T g

  t-cast
    : ∀ {Γ : Context n} {Σ gc t T S 𝐜}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ T
    → ⊢𝐜 𝐜 ⦂ T ⇒ S
    ----------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-cast t 𝐜 ⦂ S

  -- t-cast-pc
  --   : ∀ {Γ : Context n} {Σ gc gc' c t T}
  --   → Γ ⨾ Σ ⨾ gc' ⊢ t ⦂ T
  --   → ⊢ c ⦂ gc ⇒ gc'
  --   ----------------------------------------
  --   → Γ ⨾ Σ ⨾ gc ⊢ tm-cast-pc c t ⦂ T

  t-let
    : ∀ {Γ : Context n} {Σ gc t s T S}
    → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ T
    → Γ ⸴ T ⨾ Σ ⨾ gc ⊢ s ⦂ S
    -------------------------------------------
    → Γ ⨾ Σ ⨾ gc ⊢ tm-let t s ⦂ S

  -- t-error
  --   : ∀ {Γ : Context n} {Σ gc err T}
  --   ----------------------------------------
  --   → Γ ⨾ Σ ⨾ gc ⊢ tm-error err ⦂ T

⊢weakening-var
  : ∀ {Γ : Context n} {x T y S}
  → Γ ∋ x ⦂ T
  -------------------------------------------
  → liftΓ Γ y S ∋ Data.Fin.punchIn y x ⦂ T
⊢weakening-var {y = fzero} here = there here
⊢weakening-var {y = fsuc y} here = here
⊢weakening-var {y = fzero} (there Γ∋x) = there (there Γ∋x)
⊢weakening-var {y = fsuc y} (there Γ∋x) = there (⊢weakening-var Γ∋x)


⊢weakening
  : ∀ {Γ : Context n} {Σ gc t T x S}
  → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ T
  ----------------------------------------
  → liftΓ Γ x S ⨾ Σ ⨾ gc ⊢ lift t x ⦂ T
⊢weakening (t-var Γ∋y) = t-var (⊢weakening-var Γ∋y)
⊢weakening (t-bool ⊢p) = t-bool ⊢p
⊢weakening (t-unit ⊢p) = t-unit ⊢p
⊢weakening (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) = t-ptr o∈Σ ⊢cin ⊢cout ⊢p
⊢weakening (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) = t-lam (⊢weakening ⊢t) ⊢carg ⊢c ⊢cret ⊢p
⊢weakening (t-app ⊢t ⊢s) = t-app (⊢weakening ⊢t) (⊢weakening ⊢s)
-- ⊢weakening (t-prot ⊢p ⊢t) = t-prot ⊢p (⊢weakening ⊢t)
⊢weakening (t-binary ⊢t ⊢s) = t-binary (⊢weakening ⊢t) (⊢weakening ⊢s)
⊢weakening (t-if ⊢t ⊢s₁ ⊢s₂) = t-if (⊢weakening ⊢t) (⊢weakening ⊢s₁) (⊢weakening ⊢s₂)
⊢weakening (t-assign ⊢t ⊢s x x₁) = t-assign (⊢weakening ⊢t) (⊢weakening ⊢s) x x₁
⊢weakening (t-ref ⊢t ≾ℓ) = t-ref (⊢weakening ⊢t) ≾ℓ
⊢weakening (t-deref ⊢t) = t-deref (⊢weakening ⊢t)
⊢weakening (t-cast ⊢t ≾S) = t-cast (⊢weakening ⊢t) ≾S
-- ⊢weakening (t-cast-pc ⊢t ≾gc) = t-cast-pc (⊢weakening ⊢t) ≾gc
⊢weakening (t-let ⊢t ⊢s) = t-let (⊢weakening ⊢t) (⊢weakening ⊢s)
-- ⊢weakening t-error = t-error

⊢value-any-gc
  : ∀ {Γ : Context n} {Σ gc gc' v T}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val v ⦂ T
  --------------------------
  → Γ ⨾ Σ ⨾ gc' ⊢ tm-val v ⦂ T
⊢value-any-gc (t-bool ⊢p) = t-bool ⊢p
⊢value-any-gc (t-unit ⊢p) = t-unit ⊢p
⊢value-any-gc (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) = t-ptr o∈Σ ⊢cin ⊢cout ⊢p
⊢value-any-gc (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) = t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p

join-same-type
  : ∀ {Γ : Context n} {Σ gc v p R g}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val v ⦂ R ofᵀ g
  → ⊢ p ⦂ g
  -----------------------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (joinVP v p) ⦂ R ofᵀ g
join-same-type (t-bool x) ⊢p = t-bool (⊔-same-g x ⊢p)
join-same-type (t-unit x) ⊢p = t-unit (⊔-same-g x ⊢p)
join-same-type (t-ptr x x₁ x₂ x₃) ⊢p = t-ptr x x₁ x₂ (⊔-same-g x₃ ⊢p)
join-same-type (t-lam ⊢v x x₁ x₂ x₃) ⊢p = t-lam ⊢v x x₁ x₂ (⊔-same-g x₃ ⊢p)

∋-determ
  : ∀ {Γ : Context n} {y T S}
  → Γ ∋ y ⦂ T
  → Γ ∋ y ⦂ S
  --------------
  → T ≡ S
∋-determ {Γ = T' ∷ Γ} here here = refl
∋-determ {Γ = T' ∷ Γ} (there Γ∋T) (there Γ∋S) = ∋-determ {Γ = Γ} Γ∋T Γ∋S

∋-lift-refl
  : ∀ {Γ : Context n} {y S T}
  → liftΓ Γ y S ∋ y ⦂ T
  -------------------------
  → S ≡ T
∋-lift-refl {Γ = []} {y = fzero} here = refl
∋-lift-refl {Γ = T' ∷ Γ} {y = fzero} here = refl
∋-lift-refl {Γ = T' ∷ Γ} {y = fsuc y} (there ΓS∋y) = ∋-lift-refl {Γ = Γ} {y = y} ΓS∋y


subst-neq
  : ∀ {Γ T S} (x y : Fin (suc n))
  → liftΓ Γ x S ∋ y ⦂ T
  → (prf : ¬ x ≡ y)
  → Γ ∋ (Data.Fin.punchOut prf) ⦂ T
subst-neq x y v-typing neq with x ≟ᶠ y
... | yes refl = ⊥-elim (neq refl)
subst-neq fzero fzero _ _ | no x̸≡y = ⊥-elim (x̸≡y refl)
subst-neq {Γ = C ∷ Γ} fzero (fsuc y) (there ΓxS∋y) _ | no _ = ΓxS∋y
subst-neq {Γ = C ∷ Γ} (fsuc x) fzero here _ | no _ = here
subst-neq {Γ = C ∷ Γ} (fsuc x) (fsuc y) (there ΓxS∋y) neq | no _ =
  there (subst-neq {Γ = Γ} x y ΓxS∋y λ { assump → neq (cong fsuc assump) })

⊢subst-preserv
  : ∀ {Γ : Context n} {Σ gc x t s S T}
  → liftΓ Γ x S ⨾ Σ ⨾ gc ⊢ t ⦂ T
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val s ⦂ S
  -------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ t [ x ≔ tm-val s ] ⦂ T
⊢subst-preserv {x = fzero} (t-var here) ⊢s = ⊢s
⊢subst-preserv {x = fzero} (t-var (there ΓxS∋y)) ⊢s = t-var ΓxS∋y
⊢subst-preserv {Γ = T' ∷ Γ} {x = fsuc x} (t-var {x = fzero} here) ⊢s = t-var here
⊢subst-preserv {Γ = T' ∷ Γ} {x = fsuc x} (t-var {x = fsuc y} (there ΓxS∋y)) ⊢s with x ≟ᶠ y
... | yes x≡y rewrite x≡y | ∋-lift-refl ΓxS∋y = ⊢s
... | no x̸≡y = t-var (there (subst-neq x y ΓxS∋y _)) -- t-var (there (subst-neq x y ΓxS∋y _))
⊢subst-preserv (t-bool ⊢p) ⊢s = t-bool ⊢p
⊢subst-preserv (t-unit ⊢p) ⊢s = t-unit ⊢p
⊢subst-preserv (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) ⊢s = t-ptr o∈Σ ⊢cin ⊢cout ⊢p
⊢subst-preserv (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) (t-bool ⊢p') = t-lam (⊢subst-preserv ⊢t (t-bool ⊢p')) ⊢carg ⊢c ⊢cret ⊢p
⊢subst-preserv (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) (t-unit ⊢p') = t-lam (⊢subst-preserv ⊢t (t-unit ⊢p')) ⊢carg ⊢c ⊢cret ⊢p
⊢subst-preserv (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) (t-ptr o∈Σ ⊢cin ⊢cout ⊢p') = t-lam (⊢subst-preserv ⊢t (t-ptr o∈Σ ⊢cin ⊢cout ⊢p')) ⊢carg ⊢c ⊢cret ⊢p
⊢subst-preserv (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) (t-lam ⊢t' ⊢carg' ⊢c' ⊢cret' ⊢p') = t-lam (⊢subst-preserv ⊢t (⊢weakening (t-lam ⊢t' ⊢carg' ⊢c' ⊢cret' ⊢p'))) ⊢carg ⊢c ⊢cret ⊢p
⊢subst-preserv (t-app ⊢t' ⊢s') ⊢s = t-app (⊢subst-preserv ⊢t' ⊢s) (⊢subst-preserv ⊢s' ⊢s)
⊢subst-preserv (t-binary ⊢t' ⊢s') ⊢s = t-binary (⊢subst-preserv ⊢t' ⊢s) (⊢subst-preserv ⊢s' ⊢s)
-- ⊢subst-preserv (t-prot ⊢p ⊢t) ⊢s = t-prot ⊢p (⊢subst-preserv ⊢t (⊢value-any-gc ⊢s))
⊢subst-preserv (t-if ⊢t ⊢s₁ ⊢s₂) ⊢s = t-if (⊢subst-preserv ⊢t ⊢s) (⊢subst-preserv ⊢s₁ (⊢value-any-gc ⊢s)) (⊢subst-preserv ⊢s₂ (⊢value-any-gc ⊢s))
⊢subst-preserv (t-assign ⊢t' ⊢s' x x₁) ⊢s = t-assign (⊢subst-preserv ⊢t' ⊢s) (⊢subst-preserv ⊢s' ⊢s) x x₁
⊢subst-preserv (t-ref ⊢t ≾ℓ) ⊢s = t-ref (⊢subst-preserv ⊢t ⊢s) ≾ℓ
⊢subst-preserv (t-deref ⊢t) ⊢s = t-deref (⊢subst-preserv ⊢t ⊢s)
⊢subst-preserv (t-cast ⊢t ≾S) ⊢s = t-cast (⊢subst-preserv ⊢t ⊢s) ≾S
-- ⊢subst-preserv (t-cast-pc ⊢t ≾gc) ⊢s = t-cast-pc (⊢subst-preserv ⊢t (⊢value-any-gc ⊢s)) ≾gc
⊢subst-preserv (t-let ⊢t' ⊢s') (t-bool ⊢p) = t-let (⊢subst-preserv ⊢t' (t-bool ⊢p)) (⊢subst-preserv ⊢s' (t-bool ⊢p))
⊢subst-preserv (t-let ⊢t' ⊢s') (t-unit ⊢p) = t-let (⊢subst-preserv ⊢t' (t-unit ⊢p)) (⊢subst-preserv ⊢s' (t-unit ⊢p))
⊢subst-preserv (t-let ⊢t' ⊢s') (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) = t-let (⊢subst-preserv ⊢t' (t-ptr o∈Σ ⊢cin ⊢cout ⊢p)) (⊢subst-preserv ⊢s' (t-ptr o∈Σ ⊢cin ⊢cout ⊢p))
⊢subst-preserv (t-let ⊢t' ⊢s') (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) = t-let (⊢subst-preserv ⊢t' (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p)) (⊢subst-preserv ⊢s' (⊢weakening (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p))) --t-let (⊢subst-preserv ⊢t' ⊢s) (⊢subst-preserv ⊢s' {! ⊢s  !})
-- ⊢subst-preserv t-error ⊢s = t-error

⊢value⇒⊢p
  : ∀ {n} {Γ : Context n} {Σ gc v p R g}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (v of p) ⦂ R ofᵀ g
  ---------------------------------
  → ⊢ p ⦂ g
⊢value⇒⊢p (t-bool ⊢p) = ⊢p
⊢value⇒⊢p (t-unit ⊢p) = ⊢p
⊢value⇒⊢p (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) = ⊢p
⊢value⇒⊢p (t-lam _ _ _ _ ⊢p) = ⊢p

⊢value⊔p
  : ∀ {n} {Γ : Context n} {Σ gc r p p' R g g'}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of p) ⦂ R ofᵀ g
  → ⊢ p' ⦂ g'
  ---------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of (p ⊔ p')) ⦂ R ofᵀ (g ̃⋎ g')
⊢value⊔p (t-bool ⊢p) ⊢p' = t-bool (⊢-⊔-̃⋎ ⊢p ⊢p')
⊢value⊔p (t-unit ⊢p) ⊢p' = t-unit (⊢-⊔-̃⋎ ⊢p ⊢p')
⊢value⊔p (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) ⊢p' = t-ptr o∈Σ ⊢cin ⊢cout (⊢-⊔-̃⋎ ⊢p ⊢p')
⊢value⊔p (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) ⊢p' = t-lam ⊢t ⊢carg ⊢c ⊢cret (⊢-⊔-̃⋎ ⊢p ⊢p')

-- ⊢v⊔p-joinTG
--   : ∀ {n} {Γ : Context n} {Σ gc r p p' R g g'}
--   → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of (p ⊔ p')) ⦂ R ofᵀ (g ̃⋎ g')
--   -------------------------------------------------------------
--   → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of (p ⊔ p')) ⦂ joinTG (R ofᵀ g) g'
-- ⊢v⊔p-joinTG (t-bool ⊢p) = t-bool ⊢p
-- ⊢v⊔p-joinTG (t-unit ⊢p) = t-unit ⊢p
-- ⊢v⊔p-joinTG (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) = t-ptr o∈Σ ⊢cin ⊢cout ⊢p
-- ⊢v⊔p-joinTG (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) = t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p

⊢joinVP
  : ∀ {n} {Γ : Context n} {Σ gc v p T g}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val v ⦂ T
  → ⊢ p ⦂ g
  -------------------------------------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (joinVP v p) ⦂ joinTG T g
⊢joinVP (t-bool ⊢p') ⊢p = t-bool (⊢-⊔-̃⋎ ⊢p' ⊢p)
⊢joinVP (t-unit ⊢p') ⊢p = t-unit (⊢-⊔-̃⋎ ⊢p' ⊢p)
⊢joinVP (t-ptr o∈Σ ⊢cin ⊢cout ⊢p') ⊢p = t-ptr o∈Σ ⊢cin ⊢cout (⊢-⊔-̃⋎ ⊢p' ⊢p)
⊢joinVP (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p') ⊢p = t-lam ⊢t ⊢carg ⊢c ⊢cret (⊢-⊔-̃⋎ ⊢p' ⊢p)

⊢value-replace-p
  : ∀ {n} {Γ : Context n} {Σ gc r p p' R g g'}
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of p) ⦂ R ofᵀ g
  → ⊢ p' ⦂ g'
  -------------------------------------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ tm-val (r of p') ⦂ R ofᵀ g'
⊢value-replace-p (t-bool x) ⊢p' = t-bool ⊢p'
⊢value-replace-p (t-unit x) ⊢p' = t-unit ⊢p'
⊢value-replace-p (t-ptr x x₁ x₂ x₃) ⊢p' = t-ptr x x₁ x₂ ⊢p'
⊢value-replace-p (t-lam ⊢v x x₁ x₂ x₃) ⊢p' = t-lam ⊢v x x₁ x₂ ⊢p'

relax-Σ
  : ∀ {n} {Γ : Context n} {Σ Σ' gc t T}
  → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ T
  → Σ ⊆ Σ'
  ------------------------------
  → Γ ⨾ Σ' ⨾ gc ⊢ t ⦂ T
relax-Σ (t-var x∈Γ) Σ⊆Σ' = t-var x∈Γ
relax-Σ (t-bool ⊢p) Σ⊆Σ' = t-bool ⊢p
relax-Σ (t-unit ⊢p) Σ⊆Σ' = t-unit ⊢p
relax-Σ (t-ptr o∈Σ ⊢cin ⊢cout ⊢p) Σ⊆Σ' = t-ptr (Σ⊆Σ' o∈Σ) ⊢cin ⊢cout ⊢p
relax-Σ (t-lam ⊢t ⊢carg ⊢c ⊢cret ⊢p) Σ⊆Σ' = t-lam (relax-Σ ⊢t Σ⊆Σ') ⊢carg ⊢c ⊢cret ⊢p
-- relax-Σ (t-prot ⊢p ⊢t) Σ⊆Σ' = t-prot ⊢p (relax-Σ ⊢t Σ⊆Σ')
relax-Σ (t-binary ⊢t ⊢s) Σ⊆Σ' = t-binary (relax-Σ ⊢t Σ⊆Σ') (relax-Σ ⊢s Σ⊆Σ')
relax-Σ (t-app ⊢t ⊢s) Σ⊆Σ' = t-app (relax-Σ ⊢t Σ⊆Σ') (relax-Σ ⊢s Σ⊆Σ')
relax-Σ (t-if ⊢t ⊢s₁ ⊢s₂) Σ⊆Σ' = t-if (relax-Σ ⊢t Σ⊆Σ') (relax-Σ ⊢s₁ Σ⊆Σ') (relax-Σ ⊢s₂ Σ⊆Σ')
relax-Σ (t-assign ⊢t ⊢s x x₁) Σ⊆Σ' = t-assign (relax-Σ ⊢t Σ⊆Σ') (relax-Σ ⊢s Σ⊆Σ') x x₁
relax-Σ (t-ref ⊢t ≾ℓ) Σ⊆Σ' = t-ref (relax-Σ ⊢t Σ⊆Σ') ≾ℓ
relax-Σ (t-deref ⊢t) Σ⊆Σ' = t-deref (relax-Σ ⊢t Σ⊆Σ')
relax-Σ (t-cast ⊢t ≾S) Σ⊆Σ' = t-cast (relax-Σ ⊢t Σ⊆Σ') ≾S
-- relax-Σ (t-cast-pc ⊢t ≾gc) Σ⊆Σ' = t-cast-pc (relax-Σ ⊢t Σ⊆Σ') ≾gc
relax-Σ (t-let ⊢t ⊢s) Σ⊆Σ' = t-let (relax-Σ ⊢t Σ⊆Σ') (relax-Σ ⊢s Σ⊆Σ')
-- relax-Σ t-error Σ⊆Σ' = t-error