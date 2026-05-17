open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Maybe
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_; _,_; ∃-syntax)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)


open import Label.SecurityLattice

module Surface.CompilePrecision {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Label.Precision
open import Type.Type
open import Type.Precision
open import Type.Context
open import Type.ContextPrecision
open import Coercion.Coercion
open import Coercion.Precision
open import Surface.Compile
open import Surface.Typing
open import CastCalculus.Typing
open import CastCalculus.HeapContext
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.Precision
open import GradualGuarantee.PrecisionTyping
open import Surface.Precision

private
  variable n : ℕ

cpp
  : ∀ {Γ Γ' : Context n} {gc gc' t t' ct ct' T T'}
  → Γ ⊑ᴳ Γ'
  → gc ⊑ᵍ gc'
  → t ⊑ t'
  → Γ ⨾ gc ⊢ t ⦂ T ↝ ct
  → Γ' ⨾ gc' ⊢ t' ⦂ T' ↝ ct'
  --------------------------------------------------------------
  → Γ ⨾ Γ' ∣ Σ-∅ ⨾ Σ-∅ ∣ gc ⨾ gc' ⊢ ct ⊑ ct' ⦂ T ⊑ T'

cpp Γ⊑Γ' gc⊑gc' ⊑-unit c-unit c-unit = ⊑'-val (⊑ᵛ-value ⊑ʳ-unit (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁))
cpp Γ⊑Γ' gc⊑gc' ⊑-bool c-bool c-bool = ⊑'-val (⊑ᵛ-value ⊑ʳ-bool (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁))
cpp Γ⊑Γ' gc⊑gc' (⊑-lam {T = S} {T' = S'} {P} {P'} g⊑g' S⊑S' t⊑t') (c-lam {T = T} t↝ct) (c-lam {T = T'} t'↝ct')
  with cpp (⊑ᴳ-extend Γ⊑Γ' S⊑S') g⊑g' t⊑t' t↝ct t'↝ct'
... | ⊢⊑t
  with ⊑t→⊢t (⊑ᴳ-extend Γ⊑Γ' S⊑S') ⊑ˢ∅ ⊢⊑t
... | _ , _ , T⊑T'
 = ⊑'-val (⊑ᵛ-value (⊑ʳ-lam (⊑-to-coe-g-1 g⊑g') ⊢⊑t (⊑-to-coe-1 S⊑S') (⊑-to-coe-1 T⊑T')) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁))
cpp Γ⊑Γ' gc⊑gc' ⊑-var (c-var x∈Γ) (c-var x∈Γ') = ⊑'-var x∈Γ x∈Γ'
cpp Γ⊑Γ' gc⊑gc' (⊑-app t⊑t' s⊑s') (c-app t↝ct s↝cs ≾S ≾g ≾gc) (c-app t'↝ct' s'↝cs' ≾S' ≾g' ≾gc')
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct' | cpp Γ⊑Γ' gc⊑gc' s⊑s' s↝cs s'↝cs'
... | ct⊑ct' | ⊑cs
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct' | ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ⊑cs
... | _ , _ , ⊑ᵀ-Type (⊑ᴿ-[]→ S₁⊑S₁' ⊑gc T⊑T') g⊑g' | _ , _ , S⊑S'
  = ⊑'-app
      (⊑'-cast ct⊑ct'
        (⊑-to-coe
          (≾ᵀ-Type (≾ᴿ-[]→ ≾ᵀ-refl (≾-̃⋎ ≾gc ≾g) ≾ᵀ-refl) ≾-refl)
          (≾ᵀ-Type (≾ᴿ-[]→ ≾ᵀ-refl (≾-̃⋎ ≾gc' ≾g') ≾ᵀ-refl) ≾-refl)
          (⊑ᵀ-Type (⊑ᴿ-[]→ S₁⊑S₁' ⊑gc T⊑T') g⊑g')
          (⊑ᵀ-Type (⊑ᴿ-[]→ S₁⊑S₁' (⊑ᵍ-̃⋎ gc⊑gc' g⊑g') T⊑T') g⊑g')))
      (⊑'-cast ⊑cs (⊑-to-coe ≾S ≾S' S⊑S' S₁⊑S₁'))
cpp Γ⊑Γ' gc⊑gc' (⊑-binary t⊑t' s⊑s') (c-binary t↝ct s↝cs) (c-binary t'↝ct' s'↝cs')
  = ⊑'-binary (cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct') (cpp Γ⊑Γ' gc⊑gc' s⊑s' s↝cs s'↝cs')
cpp Γ⊑Γ' gc⊑gc' (⊑-if t⊑t' s₁⊑s₁' s₂⊑s₂') (c-if {S₁ = S₁} {S₂} t↝ct s₁↝cs₁ s₂↝cs₂ SS) (c-if {S₁ = S₁'} {S₂'} t'↝ct' s₁'↝cs₁' s₂'↝cs₂' SS')
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct'
... | ct⊑ct'
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct'
... | _ , _ , ⊑ᵀ-Type _ g⊑g'
  with cpp Γ⊑Γ' (⊑ᵍ-̃⋎ gc⊑gc' g⊑g') s₁⊑s₁' s₁↝cs₁ s₁'↝cs₁' | cpp Γ⊑Γ' (⊑ᵍ-̃⋎ gc⊑gc' g⊑g') s₂⊑s₂' s₂↝cs₂ s₂'↝cs₂'
... | cs₁⊑cs₁' | cs₂⊑cs₂'
  = let S₁≾S , S₂≾S = ⋎-≾ᵀ {S₁ = S₁} {S₂ = S₂} SS in
    let S₁'≾S' , S₂'≾S' = ⋎-≾ᵀ {S₁ = S₁'} {S₂ = S₂'} SS' in
    let _ , _ , S₁⊑S₁' = ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ cs₁⊑cs₁' in
    let _ , _ , S₂⊑S₂' = ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ cs₂⊑cs₂' in
    let S⊑S' = ⋎ᵀ⊑ᵀ→⊑ᵀ S₁⊑S₁' S₂⊑S₂' SS SS'
    in ⊑'-if
      (cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct')
      (⊑'-cast cs₁⊑cs₁' (⊑-to-coe S₁≾S S₁'≾S' S₁⊑S₁' S⊑S'))
      (⊑'-cast cs₂⊑cs₂' (⊑-to-coe S₂≾S S₂'≾S' S₂⊑S₂' S⊑S'))
cpp Γ⊑Γ' gc⊑gc' (⊑-ref t⊑t') (c-ref t↝ct x x₁) (c-ref t'↝ct' x₂ x₃) --(⊑ᵀ-Type (⊑ᴿ-Ref x₄) x₅)
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct'
... | ct⊑ct'
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct'
... | _ , _ , ⊑ᵀ-Type R⊑R' ⊑g
  = ⊑'-ref
      (⊑'-cast
        ct⊑ct'
        (⊑-to-coe
          (≾ᵀ-Type ≾ᴿ-refl x)
          (≾ᵀ-Type ≾ᴿ-refl x₂)
          (⊑ᵀ-Type R⊑R' ⊑g)
          (⊑ᵀ-Type R⊑R' ⊑ᵍ-l)))
      x₁ x₃
cpp Γ⊑Γ' gc⊑gc' (⊑-deref t⊑t') (c-deref t↝ct) (c-deref t'↝ct')
  = ⊑'-deref (cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct')
cpp Γ⊑Γ' gc⊑gc' (⊑-assign t⊑t' s⊑s') (c-assign t↝ct s↝cs x x₁ x₂) (c-assign t'↝ct' s'↝cs' x₃ x₄ x₅)
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct' | cpp Γ⊑Γ' gc⊑gc' s⊑s' s↝cs s'↝cs'
... | ct⊑ct' | cs⊑cs'
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct' | ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ cs⊑cs'
... | _ , _ , ⊑ᵀ-Type (⊑ᴿ-Ref T⊑T') _ | _ , _ , S⊑S'
  = ⊑'-assign ct⊑ct' (⊑'-cast (cpp Γ⊑Γ' gc⊑gc' s⊑s' s↝cs s'↝cs') (⊑-to-coe x x₃ S⊑S' T⊑T')) x₂ x₁ x₅ x₄
cpp Γ⊑Γ' gc⊑gc' (⊑-anno t⊑t' S⊑S') (c-anno t↝ct ≾S) (c-anno t'↝ct' ≾S')
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct'
... | ct⊑ct'
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct'
... | _ , _ , T⊑T'
  = ⊑'-cast ct⊑ct' (⊑-to-coe ≾S ≾S' T⊑T' S⊑S')
cpp Γ⊑Γ' gc⊑gc' (⊑-let t⊑t' s⊑s') (c-let t↝ct s↝cs) (c-let t'↝ct' s'↝cs')
  with cpp Γ⊑Γ' gc⊑gc' t⊑t' t↝ct t'↝ct'
... | ct⊑ct'
  with ⊑t→⊢t Γ⊑Γ' ⊑ˢ∅ ct⊑ct'
... | _ , _ , T⊑T'
  = ⊑'-let ct⊑ct' (cpp (⊑ᴳ-extend Γ⊑Γ' T⊑T') gc⊑gc' s⊑s' s↝cs s'↝cs')
