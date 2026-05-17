open import Data.Nat using (ℕ; suc; _≟_)
-- open import Data.Vec
open import Data.Product using (_,_; ∃-syntax; _×_; proj₁; proj₂)
open import Data.Bool renaming (Bool to 𝔹) hiding (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.List
open import Data.Nat.Properties using (≤-refl; 1+n≰n; <⇒≤)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (yes; no; ¬_)
open import Function using (case_of_)

open import Label.SecurityLattice
open import Common

module Noninterference.NoninterferenceAux {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import CastCalculus.Syntax
open import CastCalculus.Typing
open import CastCalculus.Substitution
open import CastCalculus.HeapContext
open import CastCalculus.Heap
open import CastCalculus.HeapTyping
open import CastCalculus.TypeSafeAux
open import CastCalculus.SemanticAux
open import CastCalculus.BigStep
open import CastCalculus.Preservation
open import Noninterference.AddrCtx
open import Noninterference.ObservedEquiv
open import Noninterference.HeapObservedEquiv

private
    variable n : ℕ


open import Data.Vec using (here; there)
open import Data.Fin renaming (_≟_ to _≟ᶠ_)
open import Data.Fin.Properties using (suc-injective)


≈-r⇒r'
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂} {r₁ r₁' r₂ r₂' : RawValue 0} {C R R'}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ ≈[ ℓₒ ]≈ʳ r₂ ⦂ R
  → ⊢C C ⦂ R ⇒ R'
  → r₁ 〈 C 〉C⟶ r₁'
  → r₂ 〈 C 〉C⟶ r₂'
  --------------------------------------------------
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁' ≈[ ℓₒ ]≈ʳ r₂' ⦂ R'
≈-r⇒r' ≈-unit t-cunit rc-unit rc-unit = ≈-unit
≈-r⇒r' ≈-bool t-cbool rc-bool rc-bool = ≈-bool
≈-r⇒r' (≈-ptr-low x x₁ x₂ x₃ x₄) (t-cref x₅ x₆) (rc-ref x₉ x₁₀) (rc-ref x₇ x₈)
  with ⨾𝐜-det x₇ x₉ | ⨾𝐜-det x₈ x₁₀
... | refl | refl
  = ≈-ptr-low x x₁ x₂ (t-⨾𝐜 x₅ x₃ x₇) (t-⨾𝐜 x₄ x₆ x₁₀)
≈-r⇒r' (≈-ptr-high o₁∈A o₂∈A x₁ x₂ x₃ x₄) (t-cref x₅ x₆) (rc-ref x₉ x₁₀) (rc-ref x₇ x₈)
  with ⨾𝐜-det x₇ x₉ | ⨾𝐜-det x₈ x₁₀
... | refl | refl
  = ≈-ptr-high o₁∈A o₂∈A x₁ x₂ (t-⨾𝐜 x₅ x₃ x₇) (t-⨾𝐜 x₄ x₆ x₁₀)
≈-r⇒r' (≈-lam x x₁ x₂ x₃) (t-clam x₄ x₅ x₆) (rc-lam x₁₀ x₁₁ x₁₂) (rc-lam x₇ x₈ x₉)
  with ⨾𝐜-det x₇ x₁₀ | ⨾c-det x₈ x₁₁ | ⨾𝐜-det x₉ x₁₂
... | refl | refl | refl
  = ≈-lam x (t-⨾𝐜 x₄ x₁ x₇) (t-⨾c x₅ x₂ x₈) (t-⨾𝐜 x₃ x₆ x₉)

≈-v⇒v'
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂} {v₁ v₁' v₂ v₂' : Value 0} {𝐜 T S}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  → ⊢𝐜 𝐜 ⦂ T ⇒ S
  → v₁ 〈 𝐜 〉𝐜⟶ v₁'
  → v₂ 〈 𝐜 〉𝐜⟶ v₂'
  --------------------------------------------------
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁' ≈[ ℓₒ ]≈ᵛ v₂' ⦂ S
≈-v⇒v' {ℓₒ} {Σ₁ = Σ₁} {Σ₂} ≈v@(≈-val-low x x₁ x₂) ⊢𝐜@(t-coe {R' = R'} {g' = g'} x₇ x₈) v₁⇒@(rc-value {r' = r₁'} {p' = p'} x₃ x₄) v₂⇒@(rc-value {r' = r₂'} x₅ x₆)
  with p⇒p'-det x₄ x₆
... | refl
  with ≼-dec ⌊ p' ⌋ ℓₒ
... | yes le = ≈-val-low le (≈-r⇒r' x₁ x₇ x₃ x₅) (⊢p⇒p'-pres x₈ x₄)
... | no ge
  = let ⊢v₁ , ⊢v₂ = hole in
    ≈-val-high ge ge ⊢v₁ ⊢v₂
  where
    hole : ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r₁' of p') ⦂ R' ofᵀ g' × ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r₂' of p') ⦂ R' ofᵀ g'
    hole with ≈v→⊢v ≈v
    ... | ⊢v₁ , ⊢v₂ = ⊢v⇒v'-pres ⊢v₁ ⊢𝐜 v₁⇒ , ⊢v⇒v'-pres ⊢v₂ ⊢𝐜 v₂⇒
≈-v⇒v' {ℓₒ} {Σ₁ = Σ₁} {Σ₂} {v₁ = _ of p₁} {v₁' = r₁' of p₁'} {v₂ = _ of p₂} {v₂' = r₂' of p₂'} {S = R' ofᵀ g'} (≈-val-high x x₁ x₂ x₃) ⊢𝐜@(t-coe _ x₁') v₁⇒@(rc-value _ x₄) v₂⇒@(rc-value _ x₅)
  = ≈-val-high (⋠-trans-r x (p⇒p'→≼ x₁' x₄)) (⋠-trans-r x₁ (p⇒p'→≼ x₁' x₅)) hole1 hole2
    where
      hole1 : ∅ ⨾ Σ₁ ⨾ l ⊥ ⊢ tm-val (r₁' of p₁') ⦂ R' ofᵀ g'
      hole1 = ⊢v⇒v'-pres x₂ ⊢𝐜 v₁⇒
      hole2 : ∅ ⨾ Σ₂ ⨾ l ⊥ ⊢ tm-val (r₂' of p₂') ⦂ R' ofᵀ g'
      hole2 = ⊢v⇒v'-pres x₃ ⊢𝐜 v₂⇒
      -- hole2 :

≈ᵘ-new-eq-combine
  : ∀ {A : AddrCtx} {Σ₁ Σ₂ μ₁ μ₂} {ℓₒ : Label}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {R ℓ r₁ r₂ P}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r₁ of 𝓁 ℓ ≈[ ℓₒ ]≈ᵛ r₂ of 𝓁 ℓ ⦂ R ofᵀ l ℓ
  → let o₁ = ∥ μ₁ ∥ in
    let o₂ = ∥ μ₂ ∥ in
    let ⊢coe = to-coe-1 (R ofᵀ l ℓ) P in
  -------------------------------------------------------------------------------------------------------------------
    ∃[ A' ]
      A ⊆ᴬ A'
    × A' ∣ Σ₁ [ o₁ ⦂ R ofᵀ l ℓ ] ⨾ Σ₂ [ o₂ ⦂ R ofᵀ l ℓ ] ⊢ μ₁ [ o₁ ↦ r₁ of 𝓁 ℓ ] ≈[ ℓₒ ]≈ᵘ μ₂ [ o₂ ↦ r₂ of 𝓁 ℓ ]
    × A' ∣ ∅ ∣ Σ₁ [ o₁ ⦂ R ofᵀ l ℓ ] ⨾ Σ₂ [ o₂ ⦂ R ofᵀ l ℓ ] ⊢ r-ptr o₁ ℓ ⊢coe ⊢coe ≈[ ℓₒ ]≈ʳ r-ptr o₂ ℓ ⊢coe ⊢coe ⦂ Ref (R ofᵀ l ℓ)
≈ᵘ-new-eq-combine ≈μ (≈-val-low p≼ℓₒ ≈r ⊢p)       
  = _ , ⊆ᴬ-consᴱ (new→largerᴱ ≈μ) , ≈ᵘ-new-eq ≈μ p≼ℓₒ (≈-val-low p≼ℓₒ ≈r ⊢p)
  , ≈-ptr-low Hereᴱ Hereˢ Hereˢ ⊢to-coe-1 ⊢to-coe-1 
≈ᵘ-new-eq-combine ≈μ (≈-val-high p₁⋠ℓₒ p₂⋠ℓₒ ⊢v₁ ⊢v₂)
  using ≈μ' ← ≈ᵘ-new-l ≈μ p₁⋠ℓₒ ⊢v₁
  = _ , ⊆ᴬ-trans (⊆ᴬ-consᴸ (new→largerᴸ ≈μ)) (⊆ᴬ-consᴿ (new→largerᴿ ≈μ'))
  , ≈ᵘ-new-r ≈μ' p₂⋠ℓₒ ⊢v₂
  , ≈-ptr-high (Thereᴸ-r Hereᴸ) Hereᴿ Hereˢ Hereˢ ⊢to-coe-1 ⊢to-coe-1 

assign-eq-ptr
  : ∀ {A : AddrCtx} {Σ₁ Σ₂ μ₁ μ₂} {ℓₒ : Label}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {pc₁ pc₂ o₁ o₂ g ℓ₁ ℓ₂ cin₁ cin₂ cout₁ cout₂ p₁ p₂ v₁ v₂ v₁' v₂' v₁'' v₂'' T}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r-ptr o₁ ℓ₁ cin₁ cout₁ of p₁ ≈[ ℓₒ ]≈ᵛ r-ptr o₂ ℓ₂ cin₂ cout₂ of p₂ ⦂ Ref T ofᵀ g
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ v₁ ≈[ ℓₒ ]≈ᵛ v₂ ⦂ T
  → o₁ ↦ v₁'' ∈ μ₁
  → o₂ ↦ v₂'' ∈ μ₂
  → v₁ 〈 cin₁ 〉𝐜⟶ v₁'
  → v₂ 〈 cin₂ 〉𝐜⟶ v₂'
  → ⌊ pc₁ ⌋ ⋎ ⌊ p₁ ⌋ ≼ ℓ₁
  → ⌊ pc₂ ⌋ ⋎ ⌊ p₂ ⌋ ≼ ℓ₂
  -----------------------------------------------------------------------------------------------------------
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ [ o₁ ↦ v₁' ] ≈[ ℓₒ ]≈ᵘ μ₂ [ o₂ ↦ v₂' ]
assign-eq-ptr ≈μ {v₁' = _ of p₁} {v₂' = _ of p₂} (≈-val-low x (≈-ptr-low o∈A o∈Σ₁ o∈Σ₂ ⊢in ⊢out) ⊢p) ≈v v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂ ≼ℓ₁ ≼ℓ₂ 
  with ≈ᵘ-applyᴱ ≈μ o∈A
... | _ , _ , _ , o∈Σ₁' , o∈Σ₂' , v∈μ₁' , v∈μ₂' , _
  with ∈μ-det v∈μ₁ v∈μ₁' | ∈μ-det v∈μ₂ v∈μ₂' | ∈Σ-det o∈Σ₁ o∈Σ₁'
... | refl | refl | refl
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  = ≈ᵘ-update-eq ≈μ o∈A o∈Σ₁ o∈Σ₂ v∈μ₁' v∈μ₂' (≈-v⇒v' ≈v ⊢in v⇒v₁ v⇒v₂)
assign-eq-ptr ≈μ {v₁' = _ of p₁} {v₂' = _ of p₂} (≈-val-low x (≈-ptr-high o₁∈A o₂∈A o₁∈Σ o₂∈Σ ⊢in ⊢out) x₂) ≈v v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂ ≼ℓ₁ ≼ℓ₂ 
  using ⊢v₁ , ⊢v₂ ← ≈v→⊢v ≈v
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using ≈μ' ← ≈ᵘ-update-l ≈μ o₁∈A o₁∈Σ v∈μ₁ (⊢v⇒v'-pres ⊢v₁ ⊢in v⇒v₁)
  = ≈ᵘ-update-r ≈μ' o₂∈A o₂∈Σ v∈μ₂ (⊢v⇒v'-pres ⊢v₂ ⊢in v⇒v₂)
assign-eq-ptr ≈μ {v₁' = _ of p₁} {v₂' = _ of p₂} (≈-val-high x x₁ (t-ptr o₁∈Σ ⊢in₁ _ x₆) (t-ptr o₂∈Σ ⊢in₂ _ x₉)) ≈v v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂ ≼ℓ₁ ≼ℓ₂
  using ⊢v₁ , ⊢v₂ ← ≈v→⊢v ≈v
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  using ⊢v₁' ← ⊢v⇒v'-pres ⊢v₁ ⊢in₁ v⇒v₁
  using ⊢v₂' ← ⊢v⇒v'-pres ⊢v₂ ⊢in₂ v⇒v₂
  with ⊢value⇒⊢p ⊢v₁' | ⊢value⇒⊢p ⊢v₂'
... | ⊢𝓁 | ⊢𝓁
  using ≈μ' ← ≈ᵘ-update-l ≈μ (ℓ⋠ℓₒ→∈ᴸ ≈μ (⋠-trans-r x (proj₂ (join-≼ ≼ℓ₁))) o₁∈Σ) o₁∈Σ v∈μ₁ ⊢v₁'
  = ≈ᵘ-update-r ≈μ' (ℓ⋠ℓₒ→∈ᴿ ≈μ' (⋠-trans-r x₁ (proj₂ (join-≼ ≼ℓ₂))) o₂∈Σ) o₂∈Σ v∈μ₂ ⊢v₂'

join-eq-bool
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ b₁ b₂ b₃ b₄ op p₁ p₂ p₃ p₄ g g'}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r-bool b₁ of p₁ ≈[ ℓₒ ]≈ᵛ r-bool b₃ of p₃ ⦂ Bool ofᵀ g
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r-bool b₂ of p₂ ≈[ ℓₒ ]≈ᵛ r-bool b₄ of p₄ ⦂ Bool ofᵀ g'
  -----------------------------------------------------------------------------------------------------------------------
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r-bool (b₁ ⟦ op ⟧ b₂) of (p₁ ⊔ p₂) ≈[ ℓₒ ]≈ᵛ r-bool (b₃ ⟦ op ⟧ b₄) of (p₃ ⊔ p₄) ⦂ Bool ofᵀ (g  ̃⋎ g')
join-eq-bool {p₁ = p₁} {p₂} {p₃} {p₄} (≈-val-low x ≈-bool x₂) (≈-val-low x₃ ≈-bool x₅)
  = ≈-val-low (⊔-≼-rev {p₁} {p₂} x x₃) ≈-bool (⊢-⊔-̃⋎ x₂ x₅)
join-eq-bool {p₁ = p₁} {p₂} {p₃} {p₄} (≈-val-low x ≈-bool x₂) (≈-val-high x₃ x₄ x₅ x₆)
  = ≈-val-high (⋠-trans-r x₃ (join-≼-⌊·⌋-r {p₂} {p₁})) (⋠-trans-r x₄ (join-≼-⌊·⌋-r {p₄} {p₁})) (t-bool (⊢-⊔-̃⋎ x₂ (⊢value⇒⊢p x₅))) (t-bool (⊢-⊔-̃⋎ x₂ (⊢value⇒⊢p x₆)))
join-eq-bool {p₁ = p₁} {p₂} {p₃} {p₄} (≈-val-high x x₁ x₂ x₃) (≈-val-low x₄ ≈-bool x₆)
  = ≈-val-high (⋠-trans-r x (join-≼-⌊·⌋ {p₁} {p₂})) (⋠-trans-r x₁ (join-≼-⌊·⌋ {p₃} {p₂})) (t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p x₂) x₆)) (t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p x₃) x₆))
join-eq-bool {p₁ = p₁} {p₂} {p₃} {p₄} (≈-val-high x x₁ x₂ x₃) (≈-val-high x₄ x₅ x₆ x₇)
  = ≈-val-high (⋠-trans-r x (join-≼-⌊·⌋ {p₁} {p₂})) (⋠-trans-r x₁ (join-≼-⌊·⌋ {p₃} {p₄})) (t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p x₂) (⊢value⇒⊢p x₆))) (t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p x₃) (⊢value⇒⊢p x₇)))

deref-eq-ptr
  : ∀ {A : AddrCtx} {Σ₁ Σ₂ μ₁ μ₂} {ℓₒ : Label}
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ∀ {o₁ o₂ g g₁ g₂ cin₁ cin₂ cout₁ cout₂ p₁ p₂ v₁ v₂ v₁' v₂' T}
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ r-ptr o₁ g₁ cin₁ cout₁ of p₁ ≈[ ℓₒ ]≈ᵛ r-ptr o₂ g₂ cin₂ cout₂ of p₂ ⦂ (Ref T) ofᵀ g
  → o₁ ↦ v₁ ∈ μ₁
  → o₂ ↦ v₂ ∈ μ₂
  → v₁ 〈 cout₁ 〉𝐜⟶ v₁'
  → v₂ 〈 cout₂ 〉𝐜⟶ v₂'
  -------------------------------------------------------------------------
  → A ∣ ∅ ∣ Σ₁ ⨾ Σ₂ ⊢ joinVP v₁' p₁ ≈[ ℓₒ ]≈ᵛ joinVP v₂' p₂ ⦂ joinTG T g
deref-eq-ptr ≈μ (≈-val-low x (≈-ptr-low o∈A' o∈Σ₁ o∈Σ₂ _ ⊢out) ⊢p) v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂
  with ≈ᵘ-applyᴱ ≈μ o∈A'
... | _ , _ , _ , o∈Σ₁' , o∈Σ₂' , v∈μ₁' , v∈μ₂' , ≈v
  with ∈Σ-det o∈Σ₁ o∈Σ₁' | ∈Σ-det o∈Σ₂ o∈Σ₂' | ∈μ-det v∈μ₁ v∈μ₁' | ∈μ-det v∈μ₂ v∈μ₂'
... | refl | refl | refl | refl
  = ≈ᵛ-joinVP (≈-v⇒v' ≈v ⊢out v⇒v₁ v⇒v₂) (≈ᵖ-refl ⊢p)
deref-eq-ptr ≈μ (≈-val-low x (≈-ptr-high o₁∈A' o₂∈A' o∈Σ₁ o∈Σ₂ _ ⊢out) ⊢p) v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂
  with ≈ᵘ-applyᴸ ≈μ o₁∈A'
... | _ of _ , _ , o∈Σ₁' , v∈μ₁' , ⊢v₁
  with ≈ᵘ-applyᴿ ≈μ o₂∈A'
... | _ of _ , _ , o∈Σ₂' , v∈μ₂' , ⊢v₂
  with ∈Σ-det o∈Σ₁ o∈Σ₁' | ∈Σ-det o∈Σ₂ o∈Σ₂' | ∈μ-det v∈μ₁ v∈μ₁' | ∈μ-det v∈μ₂ v∈μ₂'
... | refl | refl | refl | refl
  with ∈ᴸ→ℓ⋠ℓₒ ≈μ o₁∈A' | ∈ᴿ→ℓ⋠ℓₒ ≈μ o₂∈A'
... | _ , _ , o∈Σ₁'' , ℓ⋠ℓₒ | _ , _ , o∈Σ₂'' , _
  with ∈Σ-det o∈Σ₁ o∈Σ₁'' | ∈Σ-det o∈Σ₂ o∈Σ₂''
... | refl | refl
  with ⊢value⇒⊢p ⊢v₁ | ⊢value⇒⊢p ⊢v₂
... | ⊢𝓁 | ⊢𝓁
  using ≈v ← ≈-val-high ℓ⋠ℓₒ ℓ⋠ℓₒ ⊢v₁ ⊢v₂
  = ≈ᵛ-joinVP (≈-v⇒v' ≈v ⊢out v⇒v₁ v⇒v₂) (≈ᵖ-refl ⊢p)
deref-eq-ptr ≈μ (≈-val-high x x₁ (t-ptr o∈Σ₁ x₃ x₄ x₅) (t-ptr o∈Σ₂ x₇ x₈ x₉)) v∈μ₁ v∈μ₂ v⇒v₁ v⇒v₂
  using ⊢μ₁ , ⊢μ₂ ← ≈μ→⊢μ ≈μ
  with ⊢μ₁ o∈Σ₁
... | _ , v∈μ₁' , ⊢v₁
  with ⊢μ₂ o∈Σ₂
... | _ , v∈μ₂' , ⊢v₂
  with ∈μ-det v∈μ₁ v∈μ₁' | ∈μ-det v∈μ₂ v∈μ₂'
... | refl | refl
  = ≈ᵛ-joinVP-high (⊢v⇒v'-pres ⊢v₁ x₄ v⇒v₁) (⊢v⇒v'-pres ⊢v₂ x₈ v⇒v₂) x x₁ x₅ x₉

≈ᵖ-⇓-high-pc-l
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc t v T μ₁ μ₁' μ₂ pc}
  → ¬ (⌊ pc ⌋ ≼ ℓₒ)
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⊢ pc ⦂ gc
  → ∅ ⨾ Σ₁ ⨾ gc ⊢ t ⦂ T
  → t ∣ μ₁ ∣ pc ⇓ v ∣ μ₁'
  -----------------------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × ∅ ⨾ Σ₁' ⨾ gc ⊢ tm-val v ⦂ T
    × A' ∣ Σ₁' ⨾ Σ₂ ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢v b-val = _ , _ , ⊆ᴬ-refl , ⊆-refl , ⊢v , ≈μ
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc (t-binary ⊢t ⊢s) (b-binary t⇓b s⇓b)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢b' , ≈μ'' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓b
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p ⊢b) (⊢value⇒⊢p ⊢b')) , ≈μ''
≈ᵖ-⇓-high-pc-l {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-app ⊢t ⊢s) (b-app t⇓λ s⇓v v⇒v₁ pc⇒ λ[v₁]⇓v₂ v₁⇒v₂)
  with ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓λ
... | _ , _ , ⊆A , ⊆Σ , t-lam ⊢λ ⊢arg ⊢c ⊢out ⊢p , ≈μ'
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓v
  using ⊢v₁ ← ⊢v⇒v'-pres ⊢v ⊢arg v⇒v₁
  using ⊢λ[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢λ ⊆Σ') (⊢value-any-gc ⊢v₁)
  using _ , _ , ⊆A'' , ⊆Σ'' , ⊢v₁' , ≈μ''' ← ≈ᵖ-⇓-high-pc-l (⋠-trans-r pc⋠ℓₒ (proj₁ (⊔-≼ {pc} (p⇒p'→≼ ⊢c pc⇒)))) ≈μ'' (⊢p⇒p'-pres ⊢c pc⇒) ⊢λ[v] λ[v₁]⇓v₂
  = _ , _ , ⊆ᴬ-trans (⊆ᴬ-trans ⊆A ⊆A') ⊆A'' , ⊆-trans (⊆-trans ⊆Σ ⊆Σ') ⊆Σ''
  , ⊢value-any-gc (⊢joinVP (⊢v⇒v'-pres ⊢v₁' ⊢out v₁⇒v₂) ⊢p) , ≈μ'''
≈ᵖ-⇓-high-pc-l {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-true t⇓b s⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using ⊢p ← ⊢value⇒⊢p ⊢b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-l (⋠-trans-r pc⋠ℓₒ (join-≼-⌊·⌋ {pc})) ≈μ' (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₁ ⊆Σ) s⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p , ≈μ''
≈ᵖ-⇓-high-pc-l {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-false t⇓b s⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using ⊢p ← ⊢value⇒⊢p ⊢b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-l (⋠-trans-r pc⋠ℓₒ (join-≼-⌊·⌋ {pc})) ≈μ' (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₂ ⊆Σ) s⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p , ≈μ''
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc (t-ref ⊢t x₁) (b-ref t⇓v x)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  with ⊢value⇒⊢p ⊢v
... | ⊢𝓁
  = _ , _ , ⊆ᴬ-trans ⊆A (⊆ᴬ-consᴸ (new→largerᴸ ≈μ')) , ⊆-trans ⊆Σ (⊆-new (proj₁ (≈μ→⊢μ ≈μ')))
  , t-ptr Hereˢ ⊢to-coe-1 ⊢to-coe-1 ⊢𝓁
  , ≈ᵘ-new-l ≈μ' (⋠-trans-r pc⋠ℓₒ x) (⊢value-any-gc ⊢v)
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc (t-deref ⊢t) (b-deref t⇓o v∈μ x₁)
  using _ , _ , ⊆A , ⊆Σ , ⊢o , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓o
  with ⊢o
... | t-ptr x₃ x₄ x₅ x₆
  using ⊢μ₁ , _ ← ≈μ→⊢μ ≈μ'
  using _ , v∈μ' , ⊢v ← ⊢μ₁ x₃
  with ∈μ-det v∈μ v∈μ'
... | refl
  = _ , _ , ⊆A , ⊆Σ , ⊢joinVP (⊢v⇒v'-pres (⊢value-any-gc ⊢v) x₅ x₁) x₆ , ≈μ'
≈ᵖ-⇓-high-pc-l {ℓₒ} {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-assign ⊢t ⊢s x x₁) (b-assign {v₁ = _ of p} t⇓o s⇓v o∈μ v⇒v' x₂)
  using _ , _ , ⊆A , ⊆Σ , ⊢o , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓o
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓v
  with ⊢o
... | t-ptr x₃ x₄ x₅ x₆
  using ⊢μ₁ , _ ← ≈μ→⊢μ ≈μ''
  using _ , v'∈μ' , _ ← ⊢μ₁ (⊆Σ' x₃)
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ' , t-unit ⊢𝓁 
  , ≈ᵘ-update-l ≈μ'' (ℓ⋠ℓₒ→∈ᴸ ≈μ'' (⋠-trans-r pc⋠ℓₒ (≼-trans (≼-join-self {⌊ pc ⌋}) x₂)) (⊆Σ' x₃)) (⊆Σ' x₃) v'∈μ' (⊢value-any-gc (⊢v⇒v'-pres ⊢v x₄ v⇒v'))
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc (t-cast ⊢t ⊢𝐜) (b-cast t⇓v v⇒)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  = _ , _ , ⊆A , ⊆Σ , ⊢v⇒v'-pres ⊢v ⊢𝐜 v⇒ , ≈μ'
≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc (t-let ⊢t ⊢s) (b-let t⇓v s[v]⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  using ⊢s[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢s ⊆Σ) ⊢v
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v' , ≈μ'' ← ≈ᵖ-⇓-high-pc-l pc⋠ℓₒ ≈μ' ⊢pc ⊢s[v] s[v]⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ' , ⊢v' , ≈μ''

≈ᵖ-⇓-high-pc-r
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc t v T μ₁ μ₂ μ₂' pc}
  → ¬ (⌊ pc ⌋ ≼ ℓₒ)
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⊢ pc ⦂ gc
  → ∅ ⨾ Σ₂ ⨾ gc ⊢ t ⦂ T
  → t ∣ μ₂ ∣ pc ⇓ v ∣ μ₂'
  -----------------------------------------------------------
  → ∃[ A' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₂ ⊆ Σ₂'
    × ∅ ⨾ Σ₂' ⨾ gc ⊢ tm-val v ⦂ T
    × A' ∣ Σ₁ ⨾ Σ₂' ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂'
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢v b-val = _ , _ , ⊆ᴬ-refl , ⊆-refl , ⊢v , ≈μ
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc (t-binary ⊢t ⊢s) (b-binary t⇓b s⇓b)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢b' , ≈μ'' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓b
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , t-bool (⊢-⊔-̃⋎ (⊢value⇒⊢p ⊢b) (⊢value⇒⊢p ⊢b')) , ≈μ''
≈ᵖ-⇓-high-pc-r {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-app ⊢t ⊢s) (b-app t⇓λ s⇓v v⇒v₁ pc⇒ λ[v₁]⇓v₂ v₁⇒v₂)
  with ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓λ
... | _ , _ , ⊆A , ⊆Σ , t-lam ⊢λ ⊢arg ⊢c ⊢out ⊢p , ≈μ'
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓v
  using ⊢v₁ ← ⊢v⇒v'-pres ⊢v ⊢arg v⇒v₁
  using ⊢λ[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢λ ⊆Σ') (⊢value-any-gc ⊢v₁)
  using _ , _ , ⊆A'' , ⊆Σ'' , ⊢v₁' , ≈μ''' ← ≈ᵖ-⇓-high-pc-r (⋠-trans-r pc⋠ℓₒ (proj₁ (⊔-≼ {pc} (p⇒p'→≼ ⊢c pc⇒)))) ≈μ'' (⊢p⇒p'-pres ⊢c pc⇒) ⊢λ[v] λ[v₁]⇓v₂
  = _ , _ , ⊆ᴬ-trans (⊆ᴬ-trans ⊆A ⊆A') ⊆A'' , ⊆-trans (⊆-trans ⊆Σ ⊆Σ') ⊆Σ''
  , ⊢value-any-gc (⊢joinVP (⊢v⇒v'-pres ⊢v₁' ⊢out v₁⇒v₂) ⊢p) , ≈μ'''
≈ᵖ-⇓-high-pc-r {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-true t⇓b s⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using ⊢p ← ⊢value⇒⊢p ⊢b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-r (⋠-trans-r pc⋠ℓₒ (join-≼-⌊·⌋ {pc})) ≈μ' (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₁ ⊆Σ) s⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p , ≈μ''
≈ᵖ-⇓-high-pc-r {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-if ⊢t ⊢s₁ ⊢s₂) (b-if-false t⇓b s⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢b , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓b
  using ⊢p ← ⊢value⇒⊢p ⊢b
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-r (⋠-trans-r pc⋠ℓₒ (join-≼-⌊·⌋ {pc})) ≈μ' (⊢-⊔-̃⋎ ⊢pc ⊢p) (relax-Σ ⊢s₂ ⊆Σ) s⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ'
  , ⊢joinVP (⊢value-any-gc ⊢v) ⊢p , ≈μ''
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc (t-ref ⊢t x₁) (b-ref t⇓v x)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  with ⊢value⇒⊢p ⊢v
... | ⊢𝓁
  = _ , _ , ⊆ᴬ-trans ⊆A (⊆ᴬ-consᴿ (new→largerᴿ ≈μ')) , ⊆-trans ⊆Σ (⊆-new (proj₂ (≈μ→⊢μ ≈μ')))
  , t-ptr Hereˢ ⊢to-coe-1 ⊢to-coe-1 ⊢𝓁
  , ≈ᵘ-new-r ≈μ' (⋠-trans-r pc⋠ℓₒ x) (⊢value-any-gc ⊢v)
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc (t-deref ⊢t) (b-deref t⇓o v'∈μ x₁)
  using _ , _ , ⊆A , ⊆Σ , ⊢o , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓o
  with ⊢o
... | t-ptr x₃ x₄ x₅ x₆
  using _ , ⊢μ₂ ← ≈μ→⊢μ ≈μ'
  using _ , v'∈μ' , ⊢v ← ⊢μ₂ x₃
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  = _ , _ , ⊆A , ⊆Σ , ⊢value-any-gc (⊢joinVP (⊢v⇒v'-pres ⊢v x₅ x₁) x₆) , ≈μ'
≈ᵖ-⇓-high-pc-r {ℓₒ} {pc = pc} pc⋠ℓₒ ≈μ ⊢pc (t-assign ⊢t ⊢s x x₁) (b-assign {v₁ = _ of p} t⇓o s⇓v v'∈μ v⇒v' x₂)
  using _ , _ , ⊆A , ⊆Σ , ⊢o , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓o
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v , ≈μ'' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ' ⊢pc (relax-Σ ⊢s ⊆Σ) s⇓v
  with ⊢o
... | t-ptr x₃ x₄ x₅ x₆
  using _ , ⊢μ₂ ← ≈μ→⊢μ ≈μ''
  using _ , v'∈μ' , _ ← ⊢μ₂ (⊆Σ' x₃)
  with ∈μ-det v'∈μ v'∈μ'
... | refl
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ' , t-unit ⊢𝓁 
  , ≈ᵘ-update-r ≈μ'' (ℓ⋠ℓₒ→∈ᴿ ≈μ'' (⋠-trans-r pc⋠ℓₒ (≼-trans (≼-join-self {⌊ pc ⌋}) x₂)) (⊆Σ' x₃)) (⊆Σ' x₃) v'∈μ' (⊢value-any-gc (⊢v⇒v'-pres ⊢v x₄ v⇒v'))
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc (t-cast ⊢t ⊢𝐜) (b-cast t⇓v v⇒)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  = _ , _ , ⊆A , ⊆Σ , ⊢v⇒v'-pres ⊢v ⊢𝐜 v⇒ , ≈μ'
≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc (t-let ⊢t ⊢s) (b-let t⇓v s[v]⇓v)
  using _ , _ , ⊆A , ⊆Σ , ⊢v , ≈μ' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ ⊢pc ⊢t t⇓v
  using ⊢s[v] ← ⊢subst-preserv {x = fzero} (relax-Σ ⊢s ⊆Σ) ⊢v
  using _ , _ , ⊆A' , ⊆Σ' , ⊢v' , ≈μ'' ← ≈ᵖ-⇓-high-pc-r pc⋠ℓₒ ≈μ' ⊢pc ⊢s[v] s[v]⇓v
  = _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆-trans ⊆Σ ⊆Σ' , ⊢v' , ≈μ''


≈ᵖ-⇓-high-pc
  : ∀ {ℓₒ : Label} {A Σ₁ Σ₂ gc₁ gc₂ t₁ t₂ v₁ v₂ T₁ T₂ μ₁ μ₁' μ₂ μ₂' pc₁ pc₂}
  → ¬ (⌊ pc₁ ⌋ ≼ ℓₒ)
  → ¬ (⌊ pc₂ ⌋ ≼ ℓₒ)
  → A ∣ Σ₁ ⨾ Σ₂ ⊢ μ₁ ≈[ ℓₒ ]≈ᵘ μ₂
  → ⊢ pc₁ ⦂ gc₁
  → ⊢ pc₂ ⦂ gc₂
  → ∅ ⨾ Σ₁ ⨾ gc₁ ⊢ t₁ ⦂ T₁
  → ∅ ⨾ Σ₂ ⨾ gc₂ ⊢ t₂ ⦂ T₂
  → t₁ ∣ μ₁ ∣ pc₁ ⇓ v₁ ∣ μ₁'
  → t₂ ∣ μ₂ ∣ pc₂ ⇓ v₂ ∣ μ₂'
  -----------------------------------------------------------
  → ∃[ A' ] ∃[ Σ₁' ] ∃[ Σ₂' ]
      A ⊆ᴬ A'
    × Σ₁ ⊆ Σ₁'
    × Σ₂ ⊆ Σ₂'
    × ∅ ⨾ Σ₁' ⨾ gc₁ ⊢ tm-val v₁ ⦂ T₁
    × ∅ ⨾ Σ₂' ⨾ gc₂ ⊢ tm-val v₂ ⦂ T₂
    × A' ∣ Σ₁' ⨾ Σ₂' ⊢ μ₁' ≈[ ℓₒ ]≈ᵘ μ₂'
≈ᵖ-⇓-high-pc pc₁⋠ℓₒ pc₂⋠ℓₒ ≈μ ⊢pc₁ ⊢pc₂ ⊢t₁ ⊢t₂ t₁⇓v t₂⇓v
  using _ , _ , ⊆A , ⊆Σ₁ , ⊢v₁ , ≈μ' ← ≈ᵖ-⇓-high-pc-l pc₁⋠ℓₒ ≈μ ⊢pc₁ ⊢t₁ t₁⇓v
  using _ , _ , ⊆A' , ⊆Σ₂ , ⊢v₂ , ≈μ'' ← ≈ᵖ-⇓-high-pc-r pc₂⋠ℓₒ ≈μ' ⊢pc₂ ⊢t₂ t₂⇓v
  = _ , _ , _ , ⊆ᴬ-trans ⊆A ⊆A' , ⊆Σ₁ , ⊆Σ₂ , ⊢v₁ , ⊢v₂ , ≈μ''