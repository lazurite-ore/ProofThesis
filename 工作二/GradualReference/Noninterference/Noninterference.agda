open import Data.Nat using (ℕ; suc; _≟_)
-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹) hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
open import Relation.Nullary using (yes; no; ¬_)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module GradualReference.Noninterference.Noninterference {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.Syntax
open import GradualReference.CastCalculus.Typing
open import GradualReference.CastCalculus.Heap
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.HeapTyping
open import GradualReference.CastCalculus.SemanticAux
open import GradualReference.CastCalculus.BigStep
open import GradualReference.CastCalculus.TypeSafeAux
open import GradualReference.CastCalculus.Preservation
open import GradualReference.Noninterference.AddrCtx
open import GradualReference.Noninterference.ObservedEquiv
open import GradualReference.Noninterference.HeapObservedEquiv
open import GradualReference.Noninterference.NoninterferenceAux

private
    variable n : ℕ


tini
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc pc₁ pc₂ T t₁ t₂ v₁ v₂ μ₁ μ₁' μ₂ μ₂'}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ T
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → pc₁ ≈[ ℓₒ ]≈ᵖ pc₂ ⦂ gc
  → t₁ ∣ μ₁ ∣ pc₁ ⇓ v₁ ∣ μ₁'
  → t₂ ∣ μ₂ ∣ pc₂ ⇓ v₂ ∣ μ₂'
  ---------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × Σ₂ ⊆ Σ₂'
    × A' ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
    × A' ∣ ∅ ∣ Σ₁' ⨾ Σ₂' ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T

tini-if
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc g pc₁ pc₂ T t₁ t₂ s₁ s₂ s₁' s₂' v₁ v₂ μ₁ μ₁' μ₂ μ₂'}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ∣ gc ⊢ t₁ ≈[ ℓₒ ]≈ t₂ ⦂ Bool ofᵀ g
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ∣ gc  ̃⋎ g ⊢ s₁ ≈[ ℓₒ ]≈ s₂ ⦂ T
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ∣ gc  ̃⋎ g ⊢ s₁' ≈[ ℓₒ ]≈ s₂' ⦂ T
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → pc₁ ≈[ ℓₒ ]≈ᵖ pc₂ ⦂ gc
  → tm-if t₁ s₁ s₁' ∣ μ₁ ∣ pc₁ ⇓ v₁ ∣ μ₁'
  → tm-if t₂ s₂ s₂' ∣ μ₂ ∣ pc₂ ⇓ v₂ ∣ μ₂'
  ---------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × Σ₂ ⊆ Σ₂'
    × A' ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
    × A' ∣ ∅ ∣ Σ₁' ⨾ Σ₂' ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ joinTG T g
tini-if ≈t ≈s ≈s' ≈μ ≈pc (b-if-true t₁⇓b s₁⇓v) (b-if-true t₂⇓b s₂⇓v)
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈b ← tini ≈t ≈μ ≈pc t₁⇓b t₂⇓b
  using ≈p ← ≈v→≈p ≈b
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈v ← tini (≈-relax-A (≈-relax-Σ ≈s ⊆Σ₁ ⊆Σ₂) ⊆A) ≈μ' (≈ᵖ-⊔ ≈pc ≈p) s₁⇓v s₂⇓v  
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂' , ≈μ'' , ≈ᵛ-joinVP ≈v ≈p
tini-if ≈t ≈s ≈s' ≈μ ≈pc (b-if-true {pc = pc₁} {p = p₁} t₁⇓b s₁⇓v) (b-if-false {pc = pc₂} {p = p₂} t₂⇓b s₂⇓v)
  with tini ≈t ≈μ ≈pc t₁⇓b t₂⇓b
... | _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈-val-high x x₁ ⊢b₁ ⊢b₂
  using ⊢s₁ , _ ← ≈t→⊢t ≈s
  using _ , ⊢s₂ ← ≈t→⊢t ≈s'
  using ⊢pc₁ , ⊢pc₂ ← ≈p→⊢p ≈pc
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ⊢v₁ , ⊢v₂ , ≈μ''
    ← ≈ᵖ-⇓-high-pc
      (⋠-trans-r x (join-≼-⌊·⌋-r {p₁} {pc₁}))
      (⋠-trans-r x₁ (join-≼-⌊·⌋-r {p₂} {pc₂}))
      ≈μ'
      (⊢-⊔-̃⋎ ⊢pc₁ (⊢value⇒⊢p ⊢b₁))
      (⊢-⊔-̃⋎ ⊢pc₂ (⊢value⇒⊢p ⊢b₂))
      (relax-Σ ⊢s₁ ⊆Σ₁)
      (relax-Σ ⊢s₂ ⊆Σ₂)
      s₁⇓v
      s₂⇓v
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂' , ≈μ''
  , ≈ᵛ-joinVP-high (⊢value-any-gc ⊢v₁) (⊢value-any-gc ⊢v₂) x x₁ (⊢value⇒⊢p ⊢b₁) (⊢value⇒⊢p ⊢b₂)
tini-if ≈t ≈s ≈s' ≈μ ≈pc (b-if-false {pc = pc₁} {p = p₁} t₁⇓b s₁⇓v) (b-if-true {pc = pc₂} {p = p₂} t₂⇓b s₂⇓v)
  with tini ≈t ≈μ ≈pc t₁⇓b t₂⇓b
... | _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈-val-high x x₁ ⊢b₁ ⊢b₂
  using _ , ⊢s₂ ← ≈t→⊢t ≈s
  using ⊢s₁ , _ ← ≈t→⊢t ≈s'
  using ⊢pc₁ , ⊢pc₂ ← ≈p→⊢p ≈pc
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ⊢v₁ , ⊢v₂ , ≈μ''
    ← ≈ᵖ-⇓-high-pc
      (⋠-trans-r x (join-≼-⌊·⌋-r {p₁} {pc₁}))
      (⋠-trans-r x₁ (join-≼-⌊·⌋-r {p₂} {pc₂}))
      ≈μ'
      (⊢-⊔-̃⋎ ⊢pc₁ (⊢value⇒⊢p ⊢b₁))
      (⊢-⊔-̃⋎ ⊢pc₂ (⊢value⇒⊢p ⊢b₂))
      (relax-Σ ⊢s₁ ⊆Σ₁)
      (relax-Σ ⊢s₂ ⊆Σ₂)
      s₁⇓v
      s₂⇓v
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂' , ≈μ''
  , ≈ᵛ-joinVP-high (⊢value-any-gc ⊢v₁) (⊢value-any-gc ⊢v₂) x x₁ (⊢value⇒⊢p ⊢b₁) (⊢value⇒⊢p ⊢b₂)
tini-if ≈t ≈s ≈s' ≈μ ≈pc (b-if-false t₁⇓b s₁⇓v) (b-if-false t₂⇓b s₂⇓v)
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈b ← tini ≈t ≈μ ≈pc t₁⇓b t₂⇓b
  using ≈p ← ≈v→≈p ≈b
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈v ← tini (≈-relax-A (≈-relax-Σ ≈s' ⊆Σ₁ ⊆Σ₂) ⊆A) ≈μ' (≈ᵖ-⊔ ≈pc ≈p) s₁⇓v s₂⇓v  
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂' , ≈μ'' , ≈ᵛ-joinVP ≈v ≈p

tini (≈-val ≈v) ≈μ ≈pc b-val b-val = _ , _ , _ , ⊆ᴬ-refl , ⊆-refl , ⊆-refl , ≈μ , ≈v
tini (≈-binary {op = op} ≈t ≈s) ≈μ ≈pc (b-binary t₁⇓b s₁⇓b) (b-binary t₂⇓b s₂⇓b)
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈b  ← tini ≈t ≈μ ≈pc t₁⇓b t₂⇓b
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈b'  ← tini (≈-relax-A (≈-relax-Σ ≈s ⊆Σ₁ ⊆Σ₂) ⊆A) ≈μ' ≈pc s₁⇓b s₂⇓b
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂'
  , ≈μ'' , join-eq-bool {op = op} (≈ᵛ-relax-A (≈ᵛ-relax-Σ ≈b ⊆Σ₁' ⊆Σ₂') ⊆A') ≈b'
tini {pc₁ = pc₁} {pc₂ = pc₂} (≈-app ≈t ≈s) ≈μ ≈pc (b-app t₁⇓λ s₁⇓v v₁⇒ pc₁⇒ λ[v]⇓v₁ v₁⇒') (b-app t₂⇓λ s₂⇓v v₂⇒ pc₂⇒ λ[v]⇓v₂ v₂⇒')
  with tini ≈t ≈μ ≈pc t₁⇓λ t₂⇓λ
... | _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈λ 
  with tini (≈-relax-A (≈-relax-Σ ≈s ⊆Σ₁ ⊆Σ₂) ⊆A) ≈μ' ≈pc s₁⇓v s₂⇓v
... | _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈v
  with ≈λ
... | ≈-val-low x (≈-lam ≈t' ⊢arg ⊢c ⊢ret) ⊢p
  using ≈v' ← ≈-v⇒v' ≈v ⊢arg v₁⇒ v₂⇒
  using ≈λ[v] ← ≈-subst-preserv {x = fzero} (≈-relax-A (≈-relax-Σ ≈t' ⊆Σ₁' ⊆Σ₂') ⊆A') ≈v'
  using _ , _ , _ , ⊆A'' , ⊆Σ₁'' , ⊆Σ₂'' , ≈μ''' , ≈v'' ← tini ≈λ[v] ≈μ'' (≈ᵖ-cast (≈ᵖ-⊔ ≈pc (≈ᵖ-refl ⊢p)) ⊢c pc₁⇒ pc₂⇒) λ[v]⇓v₁ λ[v]⇓v₂
  using ≈v''' ← ≈-v⇒v' ≈v'' ⊢ret v₁⇒' v₂⇒'
  = _ , _ , _ , ⊆ᴬ-trans ⊆A (⊆ᴬ-trans ⊆A' ⊆A'') , ⊆-trans ⊆Σ₁ (⊆-trans ⊆Σ₁' ⊆Σ₁'') , (⊆-trans ⊆Σ₂ (⊆-trans ⊆Σ₂' ⊆Σ₂'')) , ≈μ''' , ≈ᵛ-joinVP ≈v''' (≈ᵖ-refl ⊢p)
... | ≈-val-high x x₁ (t-lam {p = p₁} ⊢t₁' ⊢arg₁ ⊢c₁ ⊢out₁ ⊢p₁) (t-lam {p = p₂} ⊢t₂' ⊢arg₂ ⊢c₂ ⊢out₂ ⊢p₂)
  using ⊢v₁ , ⊢v₂ ← ≈v→⊢v ≈v
  using ⊢v₁' ← ⊢v⇒v'-pres ⊢v₁ ⊢arg₁ v₁⇒
  using ⊢v₂' ← ⊢v⇒v'-pres ⊢v₂ ⊢arg₂ v₂⇒
  using _ , _ , _ , ⊆A'' , ⊆Σ₁'' , ⊆Σ₂'' , ⊢v₁'' , ⊢v₂'' , ≈μ'''
    ← ≈ᵖ-⇓-high-pc
      (⋠-trans-r x (proj₂ (⊔-≼ {pc₁} {p₁} (p⇒p'→≼ ⊢c₁ pc₁⇒))))
      (⋠-trans-r x₁ (proj₂ (⊔-≼ {pc₂} {p₂} (p⇒p'→≼ ⊢c₂ pc₂⇒))))
      ≈μ''
      (⊢p⇒p'-pres ⊢c₁ pc₁⇒)
      (⊢p⇒p'-pres ⊢c₂ pc₂⇒)
      (⊢subst-preserv {x = fzero} (relax-Σ ⊢t₁' ⊆Σ₁') (⊢value-any-gc ⊢v₁'))
      (⊢subst-preserv {x = fzero} (relax-Σ ⊢t₂' ⊆Σ₂') (⊢value-any-gc ⊢v₂'))
      λ[v]⇓v₁
      λ[v]⇓v₂
  = _ , _ , _ , ⊆ᴬ-trans ⊆A (⊆ᴬ-trans ⊆A' ⊆A'') , ⊆-trans ⊆Σ₁ (⊆-trans ⊆Σ₁' ⊆Σ₁'') , ⊆-trans ⊆Σ₂ (⊆-trans ⊆Σ₂' ⊆Σ₂'')
  , ≈μ''' , ≈ᵛ-joinVP-high (⊢v⇒v'-pres (⊢value-any-gc ⊢v₁'') ⊢out₁ v₁⇒') (⊢v⇒v'-pres (⊢value-any-gc ⊢v₂'') ⊢out₂ v₂⇒') x x₁ ⊢p₁ ⊢p₂
tini (≈-if ≈t ≈s ≈s') ≈μ ≈pc t₁⇓v t₂⇓v = tini-if ≈t ≈s ≈s' ≈μ ≈pc t₁⇓v t₂⇓v
tini (≈-ref ≈t x) ≈μ ≈pc (b-ref t₁⇓v x₁) (b-ref t₂⇓v x₂)
  using A' , Σ₁' , Σ₂' , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈v ← tini ≈t ≈μ ≈pc t₁⇓v t₂⇓v
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ'
  using A'' , ⊆A' , ≈μ'' , ≈o ← ≈ᵘ-new-eq-combine ≈μ' ≈v
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ (⊆-new ⊢μ₁) , ⊆-trans ⊆Σ₂ (⊆-new ⊢μ₂)
  , ≈μ'' , ≈-val-low ⊥≼∙ ≈o ⊢𝓁
tini {ℓₒ} (≈-deref {g = g} {T = T} ≈t) ≈μ ≈pc (b-deref {p = p₁} {v = v₁} {v₁ = v₁'} t₁⇓o v∈μ₁ v⇒v₁) (b-deref {p = p₂} {v = v₂} {v₁ = v₂'} t₂⇓o v∈μ₂ v⇒v₂)
  using A' , Σ₁' , Σ₂' , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈o ← tini ≈t ≈μ ≈pc t₁⇓o t₂⇓o
  = _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , deref-eq-ptr ≈μ' ≈o v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂
tini {ℓₒ} (≈-assign ≈t ≈s x x₁) ≈μ ≈pc
    (b-assign {p' = p₁'} {g' = g'} {μ₂ = μ₁'} {o = o₁} {v = _ of _} {v₁ = r₁ of p₁} t₁⇓o s₁⇓v v∈μ₁ v⇒v₁ pc⊔p≼p₁')
    (b-assign {p' = p₂'} {μ₂ = μ₂'} {o = o₂} {v = _ of _} {v₁ = r₂ of p₂} t₂⇓o s₂⇓v v∈μ₂ v⇒v₂ pc⊔p≼p₂')
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈o ← tini ≈t ≈μ ≈pc t₁⇓o t₂⇓o
  using A' , Σ₁' , Σ₂' , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈v ← tini (≈-relax-A (≈-relax-Σ ≈s ⊆Σ₁ ⊆Σ₂) ⊆A) ≈μ' ≈pc s₁⇓v s₂⇓v
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂'
  , assign-eq-ptr ≈μ'' (≈ᵛ-relax-A (≈ᵛ-relax-Σ ≈o ⊆Σ₁' ⊆Σ₂') ⊆A') ≈v v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂ (proj₂ (join-≼ pc⊔p≼p₁')) (proj₂ (join-≼ pc⊔p≼p₂'))
  , ≈-val-low ⊥≼∙ ≈-unit ⊢𝓁
tini (≈-cast ≈t x) ≈μ ≈pc (b-cast t₁⇓v v⇒₁) (b-cast t₂⇓v v⇒₂)
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈v ← tini ≈t ≈μ ≈pc t₁⇓v t₂⇓v
  = _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈-v⇒v' ≈v x v⇒₁ v⇒₂
tini (≈-let ≈t ≈s) ≈μ ≈pc (b-let t₁⇓v s₁⇓v) (b-let t₂⇓v s₂⇓v)
  using _ , _ , _ , ⊆A , ⊆Σ₁ , ⊆Σ₂ , ≈μ' , ≈v ← tini ≈t ≈μ ≈pc t₁⇓v t₂⇓v
  using _ , _ , _ , ⊆A' , ⊆Σ₁' , ⊆Σ₂' , ≈μ'' , ≈v' ← tini (≈-subst-preserv {x = fzero} (≈-relax-A (≈-relax-Σ ≈s ⊆Σ₁ ⊆Σ₂) ⊆A) ≈v) ≈μ' ≈pc s₁⇓v s₂⇓v  
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ₁ ⊆Σ₁' , ⊆-trans ⊆Σ₂ ⊆Σ₂' , ≈μ'' , ≈v'