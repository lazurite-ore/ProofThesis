open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_; _≟_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl; <⇒≢ )
open import Data.Integer using (ℤ)
open import Data.Float using (Float)
open import Data.Fin using (Fin; punchIn; punchOut) renaming (suc to fsuc; zero to fzero; _≟_ to _≟f_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe
open import Data.Unit using (tt; ⊤)
open import Data.Vec
open import Data.List using (List) renaming ([] to []list; _∷_ to _∷list_)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; refl; cong)
open import Function using (case_of_)
import Level


module ReferenceTyping where
  
open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import OpenElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import PartialSemantic {{reference-impl}}

open import ReferenceSyntax
open import ReferenceAux

private
  variable
    n : ℕ

infix 6 _▹_

data _▹_ : OpenElement → OpenElement → Set where
  ▹⇨ : ∀ {T} {S} → T ⇨ S ▹ T ⇨ S
  ▹⇨⋆ : ⋆ ▹ ⋆ ⇨ ⋆
  ▹Ref : ∀ {T} {S} → TRef⟨ T ∥ S ⟩ ▹ TRef⟨ T ∥ S ⟩
  ▹Ref⋆ : ⋆ ▹ TRef⟨ ⋆ ∥ ⋆ ⟩

infix 4 _⨾_⊢_⦂_

data _⨾_⊢_⦂_ : Context n → HeapContext → Term n → OpenElement → Set where
  
  ⊢int
    : ∀ {Γ : Context n} {Σ : HeapContext} {z : ℤ}
    ------------------------------------------------------
    → Γ ⨾ Σ ⊢ tm-int z ⦂ TInt
  
  ⊢float
    : ∀ {Γ : Context n} {Σ : HeapContext} {f : Float}
    ------------------------------------------------------
    → Γ ⨾ Σ ⊢ tm-float f ⦂ TFloat
  
  ⊢unit
    : ∀ {Γ : Context n} {Σ : HeapContext}
    ------------------------------------------------------
    → Γ ⨾ Σ ⊢ tm-unit ⦂ TUnit
  
  ⊢var
    : ∀ {Γ : Context n} {Σ : HeapContext} {x : Fin n} {T}
    → Γ ∋ x ⦂ T
    ---------------------------------------------------------
    → Γ ⨾ Σ ⊢ tm-var x ⦂ T

  ⊢lam
    : ∀ {Γ : Context n} {Σ : HeapContext} {T : OpenElement} {t : Term (suc n)} {T'}
    → (Γ ⸴ T) ⨾ Σ ⊢ t ⦂ T'
    --------------------------------------------------
    → Γ ⨾ Σ ⊢ tm-lam T t ⦂ (T ⇨ T')

  ⊢app
    : ∀ {Γ : Context n} {Σ : HeapContext} {t s : Term n} {T T₁ S : OpenElement}
    → Γ ⨾ Σ ⊢ t ⦂ T
    → Γ ⨾ Σ ⊢ s ⦂ S
    → T ▹ S ⇨ T₁
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-app t s ⦂ T₁

  ⊢ptr
    : ∀ {Γ : Context n} {Σ : HeapContext} {o} {T}
    → o ⦂ T ∈ Σ
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-ptr o ⦂ TRef⟨ T ∥ T ⟩

  -- ⊢binary-int
  --   : ∀ {n} {Γ : Context n} {Σ : HeapContext} {op} {t₁ t₂ : Term n}
  --   → Γ ⨾ Σ ⊢ t₁ ⦂ TInt
  --   → Γ ⨾ Σ ⊢ t₂ ⦂ TInt
  --   ----------------------------------------
  --   → Γ ⨾ Σ ⊢ tm-binary t₁ op t₂ ⦂ TInt
  
  -- ⊢binary-float
  --   : ∀ {n} {Γ : Context n} {Σ : HeapContext} {op} {t₁ t₂ : Term n}
  --   → Γ ⨾ Σ ⊢ t₁ ⦂ TFloat
  --   → Γ ⨾ Σ ⊢ t₂ ⦂ TFloat
  --   ----------------------------------------
  --   → Γ ⨾ Σ ⊢ tm-binary t₁ op t₂ ⦂ TFloat

  ⊢ref
    : ∀ {n} {Γ : Context n} {Σ : HeapContext} {t : Term n} {T}
    → Γ ⨾ Σ ⊢ t ⦂ T
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-ref t ⦂ TRef⟨ T ∥ T ⟩

  ⊢deref
    : ∀ {n} {Γ : Context n} {Σ : HeapContext} {t : Term n} {T S₁ S₂}
    → Γ ⨾ Σ ⊢ t ⦂ T
    → T ▹ TRef⟨ S₁ ∥ S₂ ⟩
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-deref t ⦂ S₂

  ⊢assign
    : ∀ {n} {Γ : Context n} {Σ : HeapContext} {t s : Term n} {T S₁ S₂}
    → Γ ⨾ Σ ⊢ t ⦂ T
    → Γ ⨾ Σ ⊢ s ⦂ S₁
    → T ▹ TRef⟨ S₁ ∥ S₂ ⟩
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-assign t s ⦂ TUnit

  ⊢cast
    : ∀ {n} {Γ : Context n} {Σ : HeapContext} {t : Term n} {P : PPair} {T S}
    → Γ ⨾ Σ ⊢ t ⦂ T
    → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩ 
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-cast t P ⦂ S

  ⊢error : ∀ {n} {Γ : Context n} {Σ : HeapContext} {T}
    ----------------------------------------
    → Γ ⨾ Σ ⊢ tm-error ⦂ T


relax-Σ
  : ∀ {Γ : Context n} {Σ Σ' t T}
  → Γ ⨾ Σ ⊢ t ⦂ T
  → Σ ⊆ Σ'
  ------------------------------
  → Γ ⨾ Σ' ⊢ t ⦂ T
relax-Σ ⊢int ⊆Σ = ⊢int
relax-Σ ⊢float ⊆Σ = ⊢float
relax-Σ ⊢unit ⊆Σ = ⊢unit
relax-Σ (⊢var x) ⊆Σ = ⊢var x
relax-Σ (⊢lam ⊢t) ⊆Σ = ⊢lam (relax-Σ ⊢t ⊆Σ)
relax-Σ (⊢app ⊢t ⊢t₁ x) ⊆Σ = ⊢app (relax-Σ ⊢t ⊆Σ) (relax-Σ ⊢t₁ ⊆Σ) x
relax-Σ (⊢ptr x) ⊆Σ = ⊢ptr (⊆Σ x)
relax-Σ (⊢ref ⊢t) ⊆Σ = ⊢ref (relax-Σ ⊢t ⊆Σ)
relax-Σ (⊢deref ⊢t x) ⊆Σ = ⊢deref (relax-Σ ⊢t ⊆Σ) x
relax-Σ (⊢assign ⊢t ⊢s x) ⊆Σ = ⊢assign (relax-Σ ⊢t ⊆Σ) (relax-Σ ⊢s ⊆Σ) x
relax-Σ (⊢cast ⊢t x) ⊆Σ = ⊢cast (relax-Σ ⊢t ⊆Σ) x
relax-Σ ⊢error ⊆Σ = ⊢error

infix 4 _⊢_

_⊢_ : HeapContext → Heap → Set
Σ ⊢ μ = ∀ {o T}
  → o ⦂ T ∈ Σ
  → (∃[ v ] ∃[ val ]
      o ↦ (v , val) ∈ μ
    × ∅ ⨾ Σ ⊢ v ⦂ T)
 
∅⊢∅ : Σ-∅ ⊢ μ-∅
∅⊢∅ ()

⊢μ-update
  : ∀ {Σ o T μ v v' val val'}
  → ∅ ⨾ Σ ⊢ v' ⦂ T
  → Σ ⊢ μ
  → o ⦂ T ∈ Σ
  → o ↦ (v , val) ∈ μ
  --------------------------------------------------
  → Σ ⊢ μ [ o ↦ (v' , val') ]
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ {o'} o'∈Σ with o' ≟ o
⊢μ-update {o = o} ⊢v ⊢μ o∈Σ o∈μ {o'} o'∈Σ | yes refl
  using _ , _ , v'∈μ , _ ← ⊢μ o'∈Σ
  with ∈Σ-det o∈Σ o'∈Σ | ∈μ-det o∈μ v'∈μ
... | refl | refl
  = _ , _ , update→↦ v'∈μ , ⊢v
⊢μ-update {o = o} _ ⊢μ _ _ {o'} o'∈Σ | no neq
  using _ , _ , v'∈μ , ⊢v' ← ⊢μ o'∈Σ
  = _ , _ , Thereᵘ neq v'∈μ , ⊢v'

AddrLargerThanΣ
  : (o : ℕ) (Σ : HeapContext) → Set
AddrLargerThanΣ o Σ
  = ∀ {o' T}
    → o' ⦂ T ∈ Σ
    → o' < o

⊢μ→Σ<μ
  : ∀ {Σ μ}
  → Σ ⊢ μ
  -----------------------------
  → AddrLargerThanΣ ∥ μ ∥ Σ
⊢μ→Σ<μ ⊢μ o∈Σ
  using _ , _ , o∈μ , _ ← ⊢μ o∈Σ = ∈μ→< o∈μ

⊆-new
  : ∀ {Σ μ T}
  → Σ ⊢ μ
  -----------------------------
  → Σ ⊆ (Σ [ ∥ μ ∥ ⦂ T ])
⊆-new ⊢μ o∈Σ = Thereˢ (⊢μ→Σ<μ ⊢μ o∈Σ) o∈Σ

⊢μ-new
  : ∀ {Σ v T μ val}
  → ∅ ⨾ Σ ⊢ v ⦂ T
  → Σ ⊢ μ
  ---------------------------------------------------
  → Σ [ ∥ μ ∥ ⦂ T ] ⊢ μ [ ∥ μ ∥ ↦ (v , val) ]
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] with o ≟ ∥ μ ∥
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | yes refl
  with ∈Σ-det o∈Σ[T] Hereˢ
... | refl
  = _ , _ , new→↦ , relax-Σ ⊢v (⊆-new ⊢μ)
⊢μ-new {μ = μ} ⊢v ⊢μ {o} o∈Σ[T] | no neq
  with o∈Σ[T]
... | Hereˢ = ⊥-elim (neq refl)
... | Thereˢ <₁ o∈Σ
  using _ , _ , o∈μ , ⊢v ← ⊢μ o∈Σ
  = _ , _ , Thereᵘ (<⇒≢ <₁) o∈μ , relax-Σ ⊢v (⊆-new ⊢μ)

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
  : ∀ {Γ : Context n} {Σ t T x S}
  → Γ ⨾ Σ ⊢ t ⦂ T
  ----------------------------------------
  → liftΓ Γ x S ⨾ Σ ⊢ lift t x ⦂ T
⊢weakening ⊢int = ⊢int
⊢weakening ⊢float = ⊢float
⊢weakening ⊢unit = ⊢unit
⊢weakening (⊢var x) = ⊢var (⊢weakening-var x)
⊢weakening (⊢lam ⊢t) = ⊢lam (⊢weakening ⊢t)
⊢weakening (⊢app ⊢t ⊢t₁ x) = ⊢app (⊢weakening ⊢t) (⊢weakening ⊢t₁) x
⊢weakening (⊢ptr x) = ⊢ptr x
⊢weakening (⊢ref ⊢t) = ⊢ref (⊢weakening ⊢t)
⊢weakening (⊢deref ⊢t x) = ⊢deref (⊢weakening ⊢t) x
⊢weakening (⊢assign ⊢t ⊢s x) = ⊢assign (⊢weakening ⊢t) (⊢weakening ⊢s) x
⊢weakening (⊢cast ⊢t x) = ⊢cast (⊢weakening ⊢t) x
⊢weakening ⊢error = ⊢error

subst-neq
  : ∀ {Γ T S} (x y : Fin (suc n))
  → liftΓ Γ x S ∋ y ⦂ T
  → (prf : ¬ x ≡ y)
  → Γ ∋ (Data.Fin.punchOut prf) ⦂ T
subst-neq x y v-typing neq with x ≟f y
... | yes refl = ⊥-elim (neq refl)
subst-neq fzero fzero _ _ | no x̸≡y = ⊥-elim (x̸≡y refl)
subst-neq {Γ = C ∷ Γ} fzero (fsuc y) (there ΓxS∋y) _ | no _ = ΓxS∋y
subst-neq {Γ = C ∷ Γ} (fsuc x) fzero here _ | no _ = here
subst-neq {Γ = C ∷ Γ} (fsuc x) (fsuc y) (there ΓxS∋y) neq | no _ =
  there (subst-neq {Γ = Γ} x y ΓxS∋y λ { assump → neq (cong fsuc assump) })


⊢subst-preserv
  : ∀ {Γ : Context n} {Σ x t s S T}
  → liftΓ Γ x S ⨾ Σ ⊢ t ⦂ T
  → Γ ⨾ Σ ⊢ s ⦂ S
  -------------------------
  → Γ ⨾ Σ ⊢ t [ x ≔ s ] ⦂ T
⊢subst-preserv {x = fzero} (⊢var here) ⊢s = ⊢s
⊢subst-preserv {x = fzero} (⊢var (there ΓxS∋y)) ⊢s = ⊢var ΓxS∋y
⊢subst-preserv {Γ = T' ∷ Γ} {x = fsuc x} (⊢var {x = fzero} here) ⊢s = ⊢var here
⊢subst-preserv {Γ = T' ∷ Γ} {x = fsuc x} (⊢var {x = fsuc y} (there ΓxS∋y)) ⊢s with x ≟f y
... | yes x≡y rewrite x≡y | ∋-lift-refl ΓxS∋y = ⊢s
... | no x̸≡y = ⊢var (there (subst-neq x y ΓxS∋y _))
⊢subst-preserv ⊢int ⊢s = ⊢int
⊢subst-preserv ⊢float ⊢s = ⊢float
⊢subst-preserv ⊢unit ⊢s = ⊢unit
⊢subst-preserv (⊢lam ⊢t) ⊢s = ⊢lam (⊢subst-preserv ⊢t (⊢weakening ⊢s))
⊢subst-preserv (⊢app ⊢t₁ ⊢t₂ x) ⊢s = 
  ⊢app (⊢subst-preserv ⊢t₁ ⊢s) (⊢subst-preserv ⊢t₂ ⊢s) x
⊢subst-preserv (⊢ptr x) ⊢s = ⊢ptr x
⊢subst-preserv (⊢ref ⊢t) ⊢s = ⊢ref (⊢subst-preserv ⊢t ⊢s)
⊢subst-preserv (⊢deref ⊢t x) ⊢s = ⊢deref (⊢subst-preserv ⊢t ⊢s) x
⊢subst-preserv (⊢assign ⊢t₁ ⊢t₂ x) ⊢s = 
  ⊢assign (⊢subst-preserv ⊢t₁ ⊢s) (⊢subst-preserv ⊢t₂ ⊢s) x
⊢subst-preserv (⊢cast ⊢t p) ⊢s = ⊢cast (⊢subst-preserv ⊢t ⊢s) p
⊢subst-preserv ⊢error ⊢s = ⊢error

⊢plug-any :
  ∀ {E Σ Γ T t}
  → Γ ⨾ Σ ⊢ plug E t ⦂ T
  → ∃[ S ] (Γ ⨾ Σ ⊢ t ⦂ S × ∀ {t₁ Σ₁} → Σ ⊆ Σ₁ → Γ ⨾ Σ₁ ⊢ t₁ ⦂ S → Γ ⨾ Σ₁ ⊢ plug E t₁ ⦂ T)
⊢plug-any {ec-hole} ⊢plug = _ , ⊢plug , (λ ⊆Σ₁ ⊢t₁ → ⊢t₁)
⊢plug-any {ec-app-l E x} (⊢app ⊢plug ⊢s ▹₁)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢app (f ⊆Σ₁ ⊢t₁) (relax-Σ ⊢s ⊆Σ₁) ▹₁
⊢plug-any {ec-app-r v x E} (⊢app ⊢v ⊢plug ▹₁)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢app (relax-Σ ⊢v ⊆Σ₁) (f ⊆Σ₁ ⊢t₁) ▹₁
⊢plug-any {ec-ref E} (⊢ref ⊢plug)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢ref (f ⊆Σ₁ ⊢t₁)
⊢plug-any {ec-deref E} (⊢deref ⊢plug ▹₁)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢deref (f ⊆Σ₁ ⊢t₁) ▹₁
⊢plug-any {ec-assign-l E x} (⊢assign ⊢plug ⊢s ▹₁)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢assign (f ⊆Σ₁ ⊢t₁) (relax-Σ ⊢s ⊆Σ₁) ▹₁
⊢plug-any {ec-assign-r v x E} (⊢assign ⊢v ⊢plug ▹₁)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢assign (relax-Σ ⊢v ⊆Σ₁) (f ⊆Σ₁ ⊢t₁) ▹₁
⊢plug-any {ec-cast E x} (⊢cast ⊢plug ⊢P)
  using _ , ⊢t , f ← ⊢plug-any ⊢plug
  = _ , ⊢t , λ ⊆Σ₁ ⊢t₁ → ⊢cast (f ⊆Σ₁ ⊢t₁) ⊢P