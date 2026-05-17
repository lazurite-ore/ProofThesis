open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Maybe
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_; _,_)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Label.SecurityLattice

module GradualReference.Surface.CompilePreservation {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type
open import Type.Context
open import Coercion.CLabel
open import Coercion.Coercion
open import GradualReference.CastCalculus.HeapContext
open import GradualReference.CastCalculus.Typing
open import GradualReference.Surface.Typing
open import GradualReference.Surface.Syntax
open import GradualReference.Surface.Compile

private
  variable n : ℕ

compile-preserve-type
  : ∀ {Γ : Context n} {gc t t' T}
  → Γ ⨾ gc ⊢ t ⦂ T ↝ t'
  -------------------------
  → Γ ⨾ Σ-∅ ⨾ gc ⊢ t' ⦂ T
compile-preserve-type (c-var x∈Γ) = t-var x∈Γ
compile-preserve-type c-bool = t-bool ⊢𝓁
compile-preserve-type c-unit = t-unit ⊢𝓁
compile-preserve-type (c-lam t↝t')
  = let ⊢t' = compile-preserve-type t↝t'
    in t-lam ⊢t' ⊢to-coe-1 ⊢to-coe-g-1 ⊢to-coe-1 ⊢𝓁
compile-preserve-type (c-binary t↝t' s↝s')
  = let ⊢t' = compile-preserve-type t↝t' in
    let ⊢s' = compile-preserve-type s↝s'
    in t-binary ⊢t' ⊢s'
compile-preserve-type (c-app t↝t' s↝s' S≾S' g≾gc' gc≾gc')
  = let ⊢t' = compile-preserve-type t↝t' in
    let ⊢s' = compile-preserve-type s↝s'
    in t-app (t-cast ⊢t' (⊢to-coe (≾ᵀ-Type (≾ᴿ-[]→ ≾ᵀ-refl (≾-̃⋎ gc≾gc' g≾gc') ≾ᵀ-refl) ≾-refl))) (t-cast ⊢s' (⊢to-coe S≾S'))
compile-preserve-type (c-if {S = S} {S₁} {S₂} t↝t' s₁↝s₁' s₂↝s₂' SS)
  = let ⊢t' = compile-preserve-type t↝t' in
    let ⊢s₁' = compile-preserve-type s₁↝s₁' in
    let ⊢s₂' = compile-preserve-type s₂↝s₂' in
    let S₁≾S , S₂≾S = ⋎-≾ᵀ {S₁ = S₁} {S₂ = S₂} SS
    in t-if ⊢t' (t-cast ⊢s₁' (⊢to-coe S₁≾S)) (t-cast ⊢s₂' (⊢to-coe S₂≾S))
compile-preserve-type (c-assign t↝t' s↝s' S≾ g'≾g gc≾g)
  = let ⊢t' = compile-preserve-type t↝t' in
    let ⊢s' = compile-preserve-type s↝s'
    in t-assign ⊢t' (t-cast ⊢s' (⊢to-coe S≾)) gc≾g g'≾g
compile-preserve-type (c-ref t↝t' gc≾ℓ)
  = let ⊢t' = compile-preserve-type t↝t'
    in t-ref ⊢t' gc≾ℓ
compile-preserve-type (c-deref t↝t')
  = let ⊢t' = compile-preserve-type t↝t'
    in t-deref ⊢t'
compile-preserve-type (c-anno t↝t' T≾S)
  = let ⊢t' = compile-preserve-type t↝t'
    in t-cast ⊢t' (⊢to-coe T≾S)
compile-preserve-type (c-let t↝t' s↝s')
  = let ⊢t' = compile-preserve-type t↝t' in
    let ⊢s' = compile-preserve-type s↝s'
    in t-let ⊢t' ⊢s'
